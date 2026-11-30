-- Prove2me | solution 1 for PhyloCSP.rank_enum_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:27.557203+00:00
-- url     : https://prove2.me/submissions/cc300917-c596-4360-a606-a3a3447a87f1

import Mathlib
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_22.hex_37.Def_PhyloCSP_RankRelations
import Theorems.hex_77.hex_88.Thm_PhyloCSP_lemma_9_3

set_option autoImplicit false

namespace PhyloCSP.REAux

open PhyloCSP MeasureTheory Filter Topology
open scoped ENNReal

instance instInfZ : Infinite Z := inferInstanceAs (Infinite (Finset ℚ))

lemma meas_coord (a b : Z) : Measurable (fun o : Z → Z → Bool => o a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

lemma meas_true (a b : Z) : Measurable (fun o : Z → Z → Bool => o a b = true) :=
  (meas_coord a b).eq_const true

lemma meas_simRel (x y : Z) : Measurable (fun o : Z → Z → Bool => simRel o x y) := by
  unfold simRel
  exact Measurable.or measurable_const
    (Measurable.forall fun a => Measurable.imp measurable_const ((meas_true a x).iff (meas_true a y)))

lemma meas_precRel (x y : Z) : Measurable (fun o : Z → Z → Bool => precRel o x y) := by
  unfold precRel
  exact (meas_true x y).and (meas_simRel x y).not

lemma meas_decide {α : Type} [MeasurableSpace α] {p : α → Prop} [∀ a, Decidable (p a)]
    (hp : Measurable p) : Measurable (fun a => decide (p a)) := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : (fun a => decide (p a)) ⁻¹' {false} = {a | ¬ p a} := by ext a; simp
    rw [this]; exact measurableSet_setOfPred.2 hp.not
  · have : (fun a => decide (p a)) ⁻¹' {true} = {a | p a} := by ext a; simp
    rw [this]; exact measurableSet_setOfPred.2 hp

noncomputable def Fval (s p : Bool) : ℝ := if p then 1 else if s then 1 / 2 else 0

open Classical in
noncomputable def Rv (o : Z → Z → Bool) (x z : Z) : ℝ :=
  if precRel o z x then 1 else if simRel o z x then 1 / 2 else 0

open Classical in
lemma Rv_eq (o : Z → Z → Bool) (x z : Z) :
    Rv o x z = Fval (decide (simRel o z x)) (decide (precRel o z x)) := by
  unfold Rv Fval
  by_cases h1 : precRel o z x <;> by_cases h2 : simRel o z x <;> simp [h1, h2]

lemma Rv_mem (o : Z → Z → Bool) (x z : Z) : Rv o x z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold Rv; split_ifs <;> constructor <;> norm_num

lemma meas_Rv (x z : Z) : Measurable (fun o => Rv o x z) := by
  classical
  unfold Rv
  exact Measurable.ite (meas_precRel z x).setOf measurable_const
    (Measurable.ite (meas_simRel z x).setOf measurable_const measurable_const)

open Classical in
lemma card_eq_sum (e : ℕ ≃ Z) (o : Z → Z → Bool) (x : Z) (n : ℕ) :
    ((((Finset.range n).filter (fun i => precRel o (e i) x)).card : ℝ) +
      (((Finset.range n).filter (fun i => simRel o (e i) x)).card : ℝ) / 2) =
      ∑ i ∈ Finset.range n, Rv o x (e i) := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Rv
  by_cases h1 : precRel o (e i) x
  · have h2 : ¬ simRel o (e i) x := h1.2
    simp [h1, h2]
  · by_cases h2 : simRel o (e i) x <;> simp [h1, h2]

/-- the algebraic identity behind (7). -/
lemma sum_u (I J : Finset Z) (u : Z → Z → ℝ) (β γ : ℝ)
    (hu : ∀ a ∈ I, ∀ b ∈ J, u a b = β + if a = b then γ else 0) :
    ∑ a ∈ I, ∑ b ∈ J, u a b = β * I.card * J.card + γ * (I ∩ J).card := by
  classical
  calc ∑ a ∈ I, ∑ b ∈ J, u a b = ∑ a ∈ I, (β * J.card + if a ∈ J then γ else 0) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_congr rfl (fun b hb => hu a ha b hb), Finset.sum_add_distrib,
          Finset.sum_ite_eq]
        simp [mul_comm]
    _ = β * I.card * J.card + γ * (I ∩ J).card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const]
        simp only [nsmul_eq_mul]; ring

section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
  (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
  (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)

open Classical in
noncomputable def Mx (n : ℕ) (u : Fin n ↪ Z) (ω : Ω) : Fin n → Fin n → Bool × Bool :=
  fun i j => (decide (simRel (lt ω) (u i) (u j)), decide (precRel (lt ω) (u i) (u j)))

include hmeas in
lemma meas_Mx (n : ℕ) (u : Fin n ↪ Z) : Measurable (Mx lt n u) := by
  classical
  unfold Mx
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (meas_decide ((meas_simRel _ _).comp hmeas)).prodMk (meas_decide ((meas_precRel _ _).comp hmeas))

include hmeas horder hinv in
lemma mom (n : ℕ) (u v : Fin n ↪ Z) (G : (Fin n → Fin n → Bool × Bool) → ℝ) :
    ∫ ω, G (Mx lt n u ω) ∂P = ∫ ω, G (Mx lt n v ω) ∂P := by
  have h93 := lemma_9_3 P lt hmeas horder hinv n u v u.injective v.injective
  have hG : Measurable G := measurable_of_countable G
  rw [← integral_map (meas_Mx lt hmeas n u).aemeasurable hG.aestronglyMeasurable,
    ← integral_map (meas_Mx lt hmeas n v).aemeasurable hG.aestronglyMeasurable]
  unfold Mx
  rw [h93]

def emb3 (a b c : Z) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Z :=
  ⟨![a, b, c], by
    have h1 := hab.symm; have h2 := hac.symm; have h3 := hbc.symm
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

def emb2 (a b : Z) (hab : a ≠ b) : Fin 2 ↪ Z :=
  ⟨![a, b], by
    have h1 := hab.symm
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

include hmeas horder hinv in
lemma beta_const (x a b a' b' : Z) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hab' : a' ≠ b') (hax' : a' ≠ x) (hbx' : b' ≠ x) :
    ∫ ω, Rv (lt ω) x a * Rv (lt ω) x b ∂P = ∫ ω, Rv (lt ω) x a' * Rv (lt ω) x b' ∂P := by
  have := mom P lt hmeas horder hinv 3 (emb3 a b x hab hax hbx) (emb3 a' b' x hab' hax' hbx')
    (fun M => Fval (M 0 2).1 (M 0 2).2 * Fval (M 1 2).1 (M 1 2).2)
  have k1 : ∀ ω, Rv (lt ω) x a * Rv (lt ω) x b = (fun M : Fin 3 → Fin 3 → Bool × Bool =>
      Fval (M 0 2).1 (M 0 2).2 * Fval (M 1 2).1 (M 1 2).2) (Mx lt 3 (emb3 a b x hab hax hbx) ω) :=
    fun ω => by rw [Rv_eq, Rv_eq]; rfl
  have k2 : ∀ ω, Rv (lt ω) x a' * Rv (lt ω) x b' = (fun M : Fin 3 → Fin 3 → Bool × Bool =>
      Fval (M 0 2).1 (M 0 2).2 * Fval (M 1 2).1 (M 1 2).2) (Mx lt 3 (emb3 a' b' x hab' hax' hbx') ω) :=
    fun ω => by rw [Rv_eq, Rv_eq]; rfl
  rw [integral_congr_ae (ae_of_all _ k1), integral_congr_ae (ae_of_all _ k2)]
  exact this

include hmeas horder hinv in
lemma alpha_const (x a a' : Z) (hax : a ≠ x) (hax' : a' ≠ x) :
    ∫ ω, Rv (lt ω) x a * Rv (lt ω) x a ∂P = ∫ ω, Rv (lt ω) x a' * Rv (lt ω) x a' ∂P := by
  have := mom P lt hmeas horder hinv 2 (emb2 a x hax) (emb2 a' x hax')
    (fun M => Fval (M 0 1).1 (M 0 1).2 * Fval (M 0 1).1 (M 0 1).2)
  have k1 : ∀ ω, Rv (lt ω) x a * Rv (lt ω) x a = (fun M : Fin 2 → Fin 2 → Bool × Bool =>
      Fval (M 0 1).1 (M 0 1).2 * Fval (M 0 1).1 (M 0 1).2) (Mx lt 2 (emb2 a x hax) ω) :=
    fun ω => by rw [Rv_eq]; rfl
  have k2 : ∀ ω, Rv (lt ω) x a' * Rv (lt ω) x a' = (fun M : Fin 2 → Fin 2 → Bool × Bool =>
      Fval (M 0 1).1 (M 0 1).2 * Fval (M 0 1).1 (M 0 1).2) (Mx lt 2 (emb2 a' x hax') ω) :=
    fun ω => by rw [Rv_eq]; rfl
  rw [integral_congr_ae (ae_of_all _ k1), integral_congr_ae (ae_of_all _ k2)]
  exact this

include hmeas in
lemma integrable_Rv (x z : Z) : Integrable (fun ω => Rv (lt ω) x z) P :=
  Integrable.of_mem_Icc 0 1 ((meas_Rv x z).comp hmeas).aemeasurable
    (ae_of_all _ fun ω => Rv_mem _ _ _)

include hmeas in
lemma integrable_Rv2 (x a b : Z) : Integrable (fun ω => Rv (lt ω) x a * Rv (lt ω) x b) P := by
  refine Integrable.of_mem_Icc 0 1 (((meas_Rv x a).comp hmeas).mul ((meas_Rv x b).comp hmeas)).aemeasurable
    (ae_of_all _ fun ω => ?_)
  obtain ⟨h1, h2⟩ := Rv_mem (lt ω) x a
  obtain ⟨h3, h4⟩ := Rv_mem (lt ω) x b
  exact ⟨mul_nonneg h1 h3, by nlinarith⟩

include hmeas horder hinv in
/-- second moment bound for differences of sums over sets avoiding `x`. -/
lemma second_moment (x : Z) (I J : Finset Z) (hI : x ∉ I) (hJ : x ∉ J) (n : ℕ)
    (hIn : I.card ≤ n) (hJn : J.card ≤ n) (hIJ : (I.card : ℝ) - J.card ≤ 1)
    (hJI : (J.card : ℝ) - I.card ≤ 1) :
    ∫ ω, (∑ a ∈ I, Rv (lt ω) x a - ∑ b ∈ J, Rv (lt ω) x b) ^ 2 ∂P ≤ 1 + 2 * n := by
  classical
  -- pick reference leaves
  obtain ⟨a0, ha0⟩ : ∃ a0 : Z, a0 ≠ x := by
    obtain ⟨y, hy⟩ := (Set.infinite_univ (α := Z)).diff (Set.finite_singleton x) |>.nonempty
    exact ⟨y, by simpa using hy.2⟩
  obtain ⟨b0, hb0, hb0'⟩ : ∃ b0 : Z, b0 ≠ x ∧ b0 ≠ a0 := by
    obtain ⟨y, hy⟩ := ((Set.infinite_univ (α := Z)).diff
      ((Set.finite_singleton x).union (Set.finite_singleton a0))).nonempty
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, not_or,
      true_and] at hy
    exact ⟨y, hy.1, hy.2⟩
  set u : Z → Z → ℝ := fun a b => ∫ ω, Rv (lt ω) x a * Rv (lt ω) x b ∂P with hu_def
  set β := u a0 b0
  set α := u a0 a0
  have hu : ∀ a b, a ≠ x → b ≠ x → u a b = β + if a = b then α - β else 0 := by
    intro a b ha hb
    by_cases hab : a = b
    · subst hab; simp only [if_true]
      rw [show u a a = α from alpha_const P lt hmeas horder hinv x a a0 ha ha0]; ring
    · simp only [hab, if_false, add_zero]
      exact beta_const P lt hmeas horder hinv x a b a0 b0 hab ha hb (Ne.symm hb0') ha0 hb0
  have hsum : ∀ K L : Finset Z, x ∉ K → x ∉ L →
      ∑ a ∈ K, ∑ b ∈ L, u a b = β * K.card * L.card + (α - β) * (K ∩ L).card :=
    fun K L hK hL => sum_u K L u β (α - β)
      (fun a ha b hb => hu a b (fun h => hK (h ▸ ha)) (fun h => hL (h ▸ hb)))
  have hexp : ∀ ω, (∑ a ∈ I, Rv (lt ω) x a - ∑ b ∈ J, Rv (lt ω) x b) ^ 2 =
      ∑ a ∈ I, ∑ b ∈ I, Rv (lt ω) x a * Rv (lt ω) x b
        - 2 * ∑ a ∈ I, ∑ b ∈ J, Rv (lt ω) x a * Rv (lt ω) x b
        + ∑ a ∈ J, ∑ b ∈ J, Rv (lt ω) x a * Rv (lt ω) x b := by
    intro ω
    rw [show ∀ A B : ℝ, (A - B) ^ 2 = A * A - 2 * (A * B) + B * B from fun A B => by ring,
      Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have hint : ∀ K L : Finset Z,
      ∫ ω, ∑ a ∈ K, ∑ b ∈ L, Rv (lt ω) x a * Rv (lt ω) x b ∂P = ∑ a ∈ K, ∑ b ∈ L, u a b := by
    intro K L
    rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _
      (fun b _ => integrable_Rv2 P lt hmeas x a b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum _ (fun b _ => integrable_Rv2 P lt hmeas x a b)]
  have hiK : ∀ K L : Finset Z,
      Integrable (fun ω => ∑ a ∈ K, ∑ b ∈ L, Rv (lt ω) x a * Rv (lt ω) x b) P :=
    fun K L => integrable_finset_sum _ (fun a _ => integrable_finset_sum _
      (fun b _ => integrable_Rv2 P lt hmeas x a b))
  simp_rw [hexp]
  set X := fun ω => ∑ a ∈ I, ∑ b ∈ I, Rv (lt ω) x a * Rv (lt ω) x b with hX
  set Y := fun ω => ∑ a ∈ I, ∑ b ∈ J, Rv (lt ω) x a * Rv (lt ω) x b with hY
  set W := fun ω => ∑ a ∈ J, ∑ b ∈ J, Rv (lt ω) x a * Rv (lt ω) x b with hW
  have iX : Integrable X P := hiK I I
  have iY : Integrable (fun ω => 2 * Y ω) P := (hiK I J).const_mul 2
  have iW : Integrable W P := hiK J J
  have iXY : Integrable (fun ω => X ω - 2 * Y ω) P := iX.sub iY
  rw [integral_add (f := fun ω => X ω - 2 * Y ω) (g := W) iXY iW,
    integral_sub (f := X) (g := fun ω => 2 * Y ω) iX iY, integral_const_mul, hX, hY, hW,
    hint, hint, hint,
    hsum I I hI hI, hsum I J hI hJ, hsum J J hJ hJ, Finset.inter_self, Finset.inter_self]
  -- bounds on α β
  have hβ : β ∈ Set.Icc (0 : ℝ) 1 := by
    have := (integrable_Rv2 P lt hmeas x a0 b0)
    constructor
    · exact integral_nonneg fun ω => mul_nonneg (Rv_mem _ _ _).1 (Rv_mem _ _ _).1
    · calc β ≤ ∫ _, (1 : ℝ) ∂P := integral_mono this (integrable_const 1) (fun ω => by
            have h1 := Rv_mem (lt ω) x a0; have h2 := Rv_mem (lt ω) x b0
            show Rv (lt ω) x a0 * Rv (lt ω) x b0 ≤ 1
            nlinarith [h1.1, h1.2, h2.1, h2.2])
        _ = 1 := by simp
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
    have := (integrable_Rv2 P lt hmeas x a0 a0)
    constructor
    · exact integral_nonneg fun ω => mul_nonneg (Rv_mem _ _ _).1 (Rv_mem _ _ _).1
    · calc α ≤ ∫ _, (1 : ℝ) ∂P := integral_mono this (integrable_const 1) (fun ω => by
            have h1 := Rv_mem (lt ω) x a0
            show Rv (lt ω) x a0 * Rv (lt ω) x a0 ≤ 1
            nlinarith [h1.1, h1.2])
        _ = 1 := by simp
  have hk1 : ((I ∩ J).card : ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hk2 : ((I ∩ J).card : ℝ) ≤ J.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hk0 : (0 : ℝ) ≤ (I ∩ J).card := by positivity
  have hIn' : (I.card : ℝ) ≤ n := by exact_mod_cast hIn
  have hJn' : (J.card : ℝ) ≤ n := by exact_mod_cast hJn
  have hd2 : ((I.card : ℝ) - J.card) ^ 2 ≤ 1 := by nlinarith
  have e1 : β * ↑I.card * ↑I.card + (α - β) * ↑I.card -
      2 * (β * ↑I.card * ↑J.card + (α - β) * ↑(I ∩ J).card) +
      (β * ↑J.card * ↑J.card + (α - β) * ↑J.card) =
      β * ((I.card : ℝ) - J.card) ^ 2 + (α - β) * (I.card + J.card - 2 * (I ∩ J).card) := by ring
  rw [e1]
  have hm : (0 : ℝ) ≤ I.card + J.card - 2 * (I ∩ J).card := by linarith
  have hm2 : (I.card : ℝ) + J.card - 2 * (I ∩ J).card ≤ 2 * n := by linarith
  have t1 : β * ((I.card : ℝ) - J.card) ^ 2 ≤ 1 := by
    nlinarith [hβ.1, hβ.2, sq_nonneg ((I.card : ℝ) - J.card)]
  have t2 : (α - β) * (I.card + J.card - 2 * (I ∩ J).card) ≤ 2 * n := by
    have : α - β ≤ 1 := by linarith [hα.2, hβ.1]
    rcases le_or_gt (α - β) 0 with h | h
    · nlinarith
    · nlinarith
  linarith

end

end PhyloCSP.REAux

namespace PhyloCSP.REAux

open PhyloCSP MeasureTheory Filter Topology
open scoped ENNReal

section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
  (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
  (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)

noncomputable def Ssum (x : Z) (e : ℕ ≃ Z) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, Rv (lt ω) x (e i)

include hmeas in
lemma meas_Ssum (x : Z) (e : ℕ ≃ Z) (n : ℕ) : Measurable (Ssum lt x e n) := by
  unfold Ssum
  exact Finset.measurable_sum _ fun i _ => (meas_Rv x (e i)).comp hmeas

lemma Ssum_split (x : Z) (e : ℕ ≃ Z) (n : ℕ) :
    ∃ I : Finset Z, x ∉ I ∧ (n : ℝ) - 1 ≤ I.card ∧ I.card ≤ n ∧ ∀ ω : Ω,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, Ssum lt x e n ω = ∑ z ∈ I, Rv (lt ω) x z + t := by
  classical
  set M := (Finset.range n).map e.toEmbedding with hM
  have hMc : M.card = n := by simp [M]
  refine ⟨M.filter (· ≠ x), by simp, ?_, ?_, fun ω => ⟨∑ z ∈ M.filter (· = x), Rv (lt ω) x z, ?_, ?_⟩⟩
  · have h1 := Finset.card_filter_add_card_filter_not (s := M) (p := fun z => z = x)
    have h2 : (M.filter (· = x)).card ≤ 1 := by
      calc (M.filter (· = x)).card ≤ ({x} : Finset Z).card :=
            Finset.card_le_card (fun z hz => by simp at hz; simp [hz.2])
        _ = 1 := by simp
    have : n ≤ (M.filter (fun z => ¬ z = x)).card + 1 := by omega
    have : (n : ℝ) ≤ (M.filter (fun z => ¬ z = x)).card + 1 := by exact_mod_cast this
    linarith
  · have := Finset.card_filter_le M (· ≠ x); rw [hMc] at this; exact_mod_cast this
  · have hsub : M.filter (· = x) ⊆ {x} := fun z hz => by simp at hz; simp [hz.2]
    constructor
    · exact Finset.sum_nonneg fun z _ => (Rv_mem _ _ _).1
    · rcases Finset.subset_singleton_iff.1 hsub with h | h
      · rw [h]; simp
      · rw [h]; simp only [Finset.sum_singleton]; exact (Rv_mem _ _ _).2
  · unfold Ssum
    rw [add_comm, Finset.sum_filter_add_sum_filter_not M (fun z => z = x)]
    simp [M, Finset.sum_map]

lemma Ssum_mem (x : Z) (e : ℕ ≃ Z) (n : ℕ) (ω : Ω) : Ssum lt x e n ω ∈ Set.Icc (0 : ℝ) n := by
  unfold Ssum
  constructor
  · exact Finset.sum_nonneg fun i _ => (Rv_mem _ _ _).1
  · calc ∑ i ∈ Finset.range n, Rv (lt ω) x (e i) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (Rv_mem _ _ _).2
      _ = n := by simp

include hmeas horder hinv in
lemma diff_bound (x : Z) (e e' : ℕ ≃ Z) (n : ℕ) (hn : 1 ≤ n) :
    ∫ ω, ((Ssum lt x e n ω - Ssum lt x e' n ω) / n) ^ 2 ∂P ≤ 8 / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨I, hI, hI1, hI2, hIt⟩ := Ssum_split lt x e n
  obtain ⟨J, hJ, hJ1, hJ2, hJt⟩ := Ssum_split lt x e' n
  have hI2' : (I.card : ℝ) ≤ n := by exact_mod_cast hI2
  have hJ2' : (J.card : ℝ) ≤ n := by exact_mod_cast hJ2
  have hAB := second_moment P lt hmeas horder hinv x I J hI hJ n
    (by exact_mod_cast hI2) (by exact_mod_cast hJ2) (by linarith) (by linarith)
  set A : Ω → ℝ := fun ω => ∑ z ∈ I, Rv (lt ω) x z - ∑ z ∈ J, Rv (lt ω) x z with hA
  have hAm : Measurable A := (Finset.measurable_sum _ fun z _ => (meas_Rv x z).comp hmeas).sub
    (Finset.measurable_sum _ fun z _ => (meas_Rv x z).comp hmeas)
  have hAbd : ∀ ω, A ω ^ 2 ∈ Set.Icc (0 : ℝ) ((I.card + J.card : ℝ) ^ 2) := by
    intro ω
    refine ⟨sq_nonneg _, ?_⟩
    have h1 : ∑ z ∈ I, Rv (lt ω) x z ∈ Set.Icc (0 : ℝ) I.card := ⟨Finset.sum_nonneg fun z _ =>
      (Rv_mem _ _ _).1, by
        calc ∑ z ∈ I, Rv (lt ω) x z ≤ ∑ z ∈ I, (1 : ℝ) := Finset.sum_le_sum fun z _ => (Rv_mem _ _ _).2
          _ = I.card := by simp⟩
    have h2 : ∑ z ∈ J, Rv (lt ω) x z ∈ Set.Icc (0 : ℝ) J.card := ⟨Finset.sum_nonneg fun z _ =>
      (Rv_mem _ _ _).1, by
        calc ∑ z ∈ J, Rv (lt ω) x z ≤ ∑ z ∈ J, (1 : ℝ) := Finset.sum_le_sum fun z _ => (Rv_mem _ _ _).2
          _ = J.card := by simp⟩
    simp only [hA]
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have iA : Integrable (fun ω => A ω ^ 2) P :=
    Integrable.of_mem_Icc _ _ (hAm.pow_const 2).aemeasurable (ae_of_all _ hAbd)
  have iL : Integrable (fun ω => ((Ssum lt x e n ω - Ssum lt x e' n ω) / n) ^ 2) P := by
    refine Integrable.of_mem_Icc 0 1
      ((((meas_Ssum lt hmeas x e n).sub (meas_Ssum lt hmeas x e' n)).div_const _).pow_const 2).aemeasurable
      (ae_of_all _ fun ω => ⟨sq_nonneg _, ?_⟩)
    have h1 := Ssum_mem lt x e n ω; have h2 := Ssum_mem lt x e' n ω
    rw [div_pow, div_le_one (by positivity)]
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  calc ∫ ω, ((Ssum lt x e n ω - Ssum lt x e' n ω) / n) ^ 2 ∂P
      ≤ ∫ ω, (2 * A ω ^ 2 + 2) / (n : ℝ) ^ 2 ∂P := by
        refine integral_mono iL ((iA.const_mul 2).add (integrable_const 2) |>.div_const _) ?_
        intro ω
        obtain ⟨t, ht, hte⟩ := hIt ω
        obtain ⟨t', ht', hte'⟩ := hJt ω
        show ((Ssum lt x e n ω - Ssum lt x e' n ω) / n) ^ 2 ≤ (2 * A ω ^ 2 + 2) / (n : ℝ) ^ 2
        rw [div_pow, hte, hte']
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (∑ z ∈ I, Rv (lt ω) x z + t - (∑ z ∈ J, Rv (lt ω) x z + t')) = A ω + (t - t') := by
          simp only [hA]; ring
        rw [this]
        nlinarith [sq_nonneg (A ω - (t - t')), ht.1, ht.2, ht'.1, ht'.2]
    _ = (2 * ∫ ω, A ω ^ 2 ∂P + 2) / (n : ℝ) ^ 2 := by
        rw [integral_div, integral_add (iA.const_mul 2) (integrable_const 2), integral_const_mul]
        simp
    _ ≤ (2 * (1 + 2 * n) + 2) / (n : ℝ) ^ 2 := by gcongr
    _ ≤ 8 / n := by
        rw [div_le_div_iff₀ (by positivity) hnpos]
        nlinarith

lemma diff_sq_mem (x : Z) (e e' : ℕ ≃ Z) (n : ℕ) (ω : Ω) :
    ((Ssum lt x e n ω - Ssum lt x e' n ω) / n) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  have h1 := Ssum_mem lt x e n ω; have h2 := Ssum_mem lt x e' n ω
  rw [div_pow, div_le_one (by positivity)]
  nlinarith [h1.1, h1.2, h2.1, h2.2]

instance instCountZ : Countable Z := inferInstanceAs (Countable (Finset ℚ))

end

end PhyloCSP.REAux

open PhyloCSP PhyloCSP.REAux MeasureTheory Filter Topology

open Classical in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt) (e e' : ℕ ≃ Z) :
    ∀ᵐ ω ∂P, ∀ (x : Z) (c c' : ℝ),
      Tendsto (fun n : ℕ =>
        ((((Finset.range n).filter (fun i => precRel (lt ω) (e i) x)).card : ℝ) +
          (((Finset.range n).filter (fun i => simRel (lt ω) (e i) x)).card : ℝ) / 2) / n)
        atTop (𝓝 c) →
      Tendsto (fun n : ℕ =>
        ((((Finset.range n).filter (fun i => precRel (lt ω) (e' i) x)).card : ℝ) +
          (((Finset.range n).filter (fun i => simRel (lt ω) (e' i) x)).card : ℝ) / 2) / n)
        atTop (𝓝 c') →
      c = c' := by
  rw [ae_all_iff]
  intro x
  set f : ℕ → Ω → ENNReal := fun n ω =>
    ENNReal.ofReal (((Ssum lt x e n ω - Ssum lt x e' n ω) / n) ^ 2) with hf
  have hfm : ∀ n, Measurable (f n) := fun n =>
    ENNReal.measurable_ofReal.comp
      ((((meas_Ssum lt hmeas x e n).sub (meas_Ssum lt hmeas x e' n)).div_const _).pow_const 2)
  have hint : ∀ n, 1 ≤ n → ∫⁻ ω, f n ω ∂P ≤ ENNReal.ofReal (8 / n) := by
    intro n hn
    have iL : Integrable (fun ω => ((Ssum lt x e n ω - Ssum lt x e' n ω) / n) ^ 2) P :=
      Integrable.of_mem_Icc 0 1
        ((((meas_Ssum lt hmeas x e n).sub (meas_Ssum lt hmeas x e' n)).div_const _).pow_const
          2).aemeasurable (ae_of_all _ fun ω => diff_sq_mem lt x e e' n ω)
    simp only [hf]
    rw [← ofReal_integral_eq_lintegral_ofReal iL (ae_of_all _ fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (diff_bound P lt hmeas horder hinv x e e' n hn)
  have hg : Tendsto (fun n : ℕ => ENNReal.ofReal (8 / n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat 8)
  have hlim : ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop :=
          lintegral_liminf_le hfm
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (8 / n)) atTop :=
          liminf_le_liminf (eventually_atTop.2 ⟨1, hint⟩)
      _ = 0 := hg.liminf_eq
  have hae := (lintegral_eq_zero_iff (Measurable.liminf hfm)).1 hlim
  filter_upwards [hae] with ω hω
  intro c c' hc hc'
  simp only [card_eq_sum] at hc hc'
  have hc2 : Tendsto (fun n => Ssum lt x e n ω / n) atTop (𝓝 c) := hc
  have hc2' : Tendsto (fun n => Ssum lt x e' n ω / n) atTop (𝓝 c') := hc'
  have hT : Tendsto (fun n => f n ω) atTop (𝓝 (ENNReal.ofReal ((c - c') ^ 2))) := by
    have := ENNReal.tendsto_ofReal ((hc2.sub hc2').pow 2)
    refine this.congr fun n => ?_
    simp only [hf, sub_div]
  have h0 : ENNReal.ofReal ((c - c') ^ 2) = 0 := by
    rw [← hT.liminf_eq]; exact hω
  rw [ENNReal.ofReal_eq_zero] at h0
  nlinarith [sq_nonneg (c - c')]
