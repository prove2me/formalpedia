-- Prove2me | solution 1 for NSWUGHard.Red.decode
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:01:34.186793+00:00
-- url     : https://prove2.me/submissions/0db3428e-4c83-4d2b-bfbf-9964a218ba70

import Mathlib
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes
import Theorems.hex_93.hex_85.Thm_NSWUGHard_MS_es_facts

noncomputable section
open Classical

namespace NSWUGHard.Red.Decode_pf
open NSWUGHard NSWUGHard.UGInstance NSWUGHard.MS

variable {R : ℕ}


def kern (S : Finset (Fin R)) (y z : Cube 2 R) : ℝ :=
  ∏ i : Fin R, if i ∈ S then ((((2 : ℕ) : ℝ) + 1) * (if y i = z i then 1 else 0) - 1) / (((2 : ℕ) : ℝ) + 1)
    else 1 / (((2 : ℕ) : ℝ) + 1)

theorem esK (f : Cube 2 R → ℝ) (S : Finset (Fin R)) (y : Cube 2 R) :
    esComp f S y = ∑ z, kern S y z * f z := (es_facts 2 R).1 f S y

theorem degInf_eq (f : Cube 2 R → ℝ) (d : ℕ) (i : Fin R) :
    degInfluence f d i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin R) => i ∈ S ∧ S.card ≤ d),
        cubeExp (q := 2) (fun y => esComp f S y ^ 2) := (es_facts 2 R).2.2.2.2.2.2.2.1 f d i

theorem parseval (f : Cube 2 R → ℝ) :
    cubeExp (q := 2) (fun y => f y ^ 2) = ∑ S : Finset (Fin R), cubeExp (q := 2) (fun y => esComp f S y ^ 2) :=
  (es_facts 2 R).2.2.2.2.2.2.2.2.1 f

theorem cubeExp_nonneg_of (g : Cube 2 R → ℝ) (hg : ∀ y, 0 ≤ g y) : 0 ≤ cubeExp (q := 2) g := by
  unfold cubeExp; exact div_nonneg (Finset.sum_nonneg fun y _ => hg y) (by positivity)

theorem cubeExp_mono (g h : Cube 2 R → ℝ) (hgh : ∀ y, g y ≤ h y) :
    cubeExp (q := 2) g ≤ cubeExp (q := 2) h := by
  unfold cubeExp; exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hgh y) (by positivity)

theorem cubeExp_sq_le_one (f : Cube 2 R → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    cubeExp (q := 2) (fun y => f y ^ 2) ≤ 1 := by
  have h1 : cubeExp (q := 2) (fun _ : Cube 2 R => (1 : ℝ)) = 1 := by
    unfold cubeExp; simp
  calc _ ≤ cubeExp (q := 2) (fun _ : Cube 2 R => (1 : ℝ)) :=
        cubeExp_mono _ _ fun y => by nlinarith [hf y]
    _ = 1 := h1

theorem degInf_nonneg (f : Cube 2 R → ℝ) (d : ℕ) (i : Fin R) : 0 ≤ degInfluence f d i := by
  rw [degInf_eq]
  exact Finset.sum_nonneg fun S _ => cubeExp_nonneg_of _ fun y => sq_nonneg _

theorem degInf_le (f : Cube 2 R → ℝ) (d : ℕ) (i : Fin R) :
    degInfluence f d i ≤ cubeExp (q := 2) (fun y => f y ^ 2) := by
  rw [degInf_eq, parseval]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun S _ _ => cubeExp_nonneg_of _ fun y => sq_nonneg _


theorem sum_degInf_le (f : Cube 2 R → ℝ) (d : ℕ) :
    ∑ i, degInfluence f d i ≤ d * cubeExp (q := 2) (fun y => f y ^ 2) := by
  simp_rw [degInf_eq, Finset.sum_filter]
  rw [Finset.sum_comm, parseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  have hE := cubeExp_nonneg_of (fun y => esComp f S y ^ 2) fun y => sq_nonneg _
  by_cases hS : S.card ≤ d
  · simp only [hS, and_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter (fun i => i ∈ S)) = S := by ext; simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hE
  · simp only [hS, and_false, if_false, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) hE


theorem esComp_perm (σ : Equiv.Perm (Fin R)) (f : Cube 2 R → ℝ) (S : Finset (Fin R)) (y : Cube 2 R) :
    esComp (fun x => f (x ∘ σ)) S y = esComp f (S.map σ.symm.toEmbedding) (y ∘ σ) := by
  rw [esK, esK]
  let e : (Fin R → Fin 3) ≃ (Fin R → Fin 3) :=
    { toFun := fun w => w ∘ σ.symm, invFun := fun z => z ∘ σ,
      left_inv := fun w => by funext i; simp, right_inv := fun z => by funext i; simp }
  symm
  refine Fintype.sum_equiv e _ _ (fun w => ?_)
  have hw : (e w) ∘ σ = w := by funext i; simp [e]
  simp only [hw]
  congr 1
  unfold kern
  refine Fintype.prod_equiv σ _ _ (fun k => ?_)
  have hm : k ∈ S.map σ.symm.toEmbedding ↔ σ k ∈ S := by
    simp only [Finset.mem_map_equiv, Equiv.symm_symm]
  simp only [hm, Function.comp_apply, e, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

theorem cubeExp_perm (σ : Equiv.Perm (Fin R)) (g : Cube 2 R → ℝ) :
    cubeExp (q := 2) (fun x => g (x ∘ σ)) = cubeExp (q := 2) g := by
  unfold cubeExp
  congr 1
  let e : (Fin R → Fin 3) ≃ (Fin R → Fin 3) :=
    { toFun := fun x => x ∘ σ, invFun := fun x => x ∘ σ.symm,
      left_inv := fun x => by funext i; simp, right_inv := fun x => by funext i; simp }
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

theorem degInf_perm (σ : Equiv.Perm (Fin R)) (f : Cube 2 R → ℝ) (d : ℕ) (i : Fin R) :
    degInfluence (fun x => f (x ∘ σ)) d i = degInfluence f d (σ.symm i) := by
  rw [degInf_eq, degInf_eq]
  simp_rw [esComp_perm]
  have : ∀ S : Finset (Fin R), cubeExp (q := 2) (fun y => esComp f (S.map σ.symm.toEmbedding) (y ∘ σ) ^ 2)
      = cubeExp (q := 2) (fun y => esComp f (S.map σ.symm.toEmbedding) y ^ 2) :=
    fun S => cubeExp_perm σ (fun y => esComp f (S.map σ.symm.toEmbedding) y ^ 2)
  simp_rw [this]
  refine Finset.sum_nbij' (fun S => S.map σ.symm.toEmbedding) (fun S => S.map σ.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    refine ⟨?_, by simpa using hS.2⟩
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]; exact hS.1
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    refine ⟨?_, by simpa using hS.2⟩
    simp only [Finset.mem_map_equiv]; simpa using hS.1
  · intro S _; ext k; simp [Finset.mem_map_equiv]
  · intro S _; ext k; simp [Finset.mem_map_equiv]
  · intro S _; rfl

theorem card_nbrB (L : UGInstance) (b : Fin L.nB) :
    (Finset.univ.filter (fun a => (a, b) ∈ L.E)).card = L.degB b := by
  unfold UGInstance.degB
  refine Finset.card_nbij' (fun a => (a, b)) (fun e => e.1) ?_ ?_ ?_ ?_
  · intro a ha; simp at ha ⊢; exact ha
  · intro e he; simp at he ⊢; rw [← he.2]; exact he.1
  · intro a _; rfl
  · intro e he; simp at he; ext <;> simp [he.2]

theorem sum_E_univ (L : UGInstance) (F : Fin L.nA × Fin L.nB → ℝ) :
    ∑ e ∈ L.E, F e = ∑ e, if e ∈ L.E then F e else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem sum_E_byB (L : UGInstance) (F : Fin L.nA × Fin L.nB → ℝ) :
    ∑ e ∈ L.E, F e = ∑ b : Fin L.nB, ∑ a ∈ Finset.univ.filter (fun a => (a, b) ∈ L.E), F (a, b) := by
  rw [sum_E_univ, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_filter]

theorem esComp_fB (L : UGInstance) (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (b : Fin L.nB)
    (S : Finset (Fin L.R)) (y : Cube 2 L.R) :
    esComp (L.fB f b) S y = (∑ a ∈ Finset.univ.filter (fun a => (a, b) ∈ L.E),
      esComp (fun x => f a (x ∘ ⇑(L.perm (a, b)))) S y) / (L.degB b : ℝ) := by
  simp only [esK, UGInstance.fB]
  simp only [Finset.mul_sum, Finset.sum_div, mul_div_assoc]
  rw [Finset.sum_comm]

theorem degInf_fB_le (L : UGInstance) (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (b : Fin L.nB)
    (d : ℕ) (i : Fin L.R) :
    degInfluence (L.fB f b) d i ≤ (∑ a ∈ Finset.univ.filter (fun a => (a, b) ∈ L.E),
      degInfluence (f a) d ((L.perm (a, b)).symm i)) / (L.degB b : ℝ) := by
  set N := Finset.univ.filter (fun a => (a, b) ∈ L.E) with hNdef
  have hN : N.card = L.degB b := card_nbrB L b
  by_cases hdeg : L.degB b = 0
  · have h0 : L.fB f b = fun _ => 0 := by
      funext x; unfold UGInstance.fB; simp [hdeg]
    rw [h0, degInf_eq]
    simp only [hdeg, Nat.cast_zero, div_zero]
    refine le_of_eq (Finset.sum_eq_zero fun S _ => ?_)
    unfold cubeExp; simp [esK]
  have hd0 : (0 : ℝ) < L.degB b := by exact_mod_cast Nat.pos_of_ne_zero hdeg
  simp_rw [← degInf_perm]
  rw [degInf_eq]
  simp_rw [degInf_eq]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun S _ => ?_
  have hpt : ∀ y, esComp (L.fB f b) S y ^ 2 ≤
      (∑ a ∈ N, esComp (fun x => f a (x ∘ ⇑(L.perm (a, b)))) S y ^ 2) / (L.degB b : ℝ) := by
    intro y
    rw [esComp_fB, div_pow, le_div_iff₀ hd0]
    have hcs := sq_sum_le_card_mul_sum_sq (s := N)
      (f := fun a => esComp (fun x => f a (x ∘ ⇑(L.perm (a, b)))) S y)
    rw [hN] at hcs
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine (cubeExp_mono _ _ hpt).trans (le_of_eq ?_)
  unfold cubeExp
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem count_fix {n : ℕ} {β : Type} [DecidableEq β] (s : Fin n → Finset β) (a : Fin n) (t : β)
    (ht : t ∈ s a) :
    ((Fintype.piFinset s).filter (fun c => c a = t)).card * (s a).card = ∏ a', (s a').card := by
  have hset : (Fintype.piFinset s).filter (fun c => c a = t) =
      Fintype.piFinset (Function.update s a {t}) := by
    ext c
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ a'
      by_cases h : a' = a
      · subst h; simp [h2]
      · rw [Function.update_of_ne h]; exact h1 a'
    · intro h
      have ha := h a
      simp only [Function.update_self, Finset.mem_singleton] at ha
      refine ⟨fun a' => ?_, ha⟩
      by_cases h' : a' = a
      · subst h'; rw [ha]; exact ht
      · have := h a'; rwa [Function.update_of_ne h'] at this
  rw [hset, Fintype.card_piFinset]
  have hf : (fun a' => (Function.update s a {t} a').card) =
      Function.update (fun a' => (s a').card) a 1 := by
    funext a'
    by_cases h : a' = a
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [hf, Finset.prod_update_of_mem (Finset.mem_univ a), one_mul,
    Finset.sdiff_singleton_eq_erase, mul_comm]
  exact Finset.mul_prod_erase _ (fun a' => (s a').card) (Finset.mem_univ a)

theorem decode_main (L : UGInstance) (hreg : L.IsBiregular) (ε τ : ℝ) (d : ℕ) (hε0 : 0 < ε)
    (hτ : 0 < τ) (hd : 1 ≤ d) (hNo : L.No (ε * τ ^ 2 / (8 * d)))
    (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (hf : ∀ a x, 0 ≤ f a x ∧ f a x ≤ 1) :
    ((L.goodNodes f d τ).card : ℝ) ≤ ε * (L.nB : ℝ) := by
  by_contra hcon
  push Not at hcon
  set B' := L.goodNodes f d τ with hB'def
  have hB'ne : B'.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) ≤ ε * L.nB := by positivity
    exact_mod_cast (lt_of_le_of_lt this hcon)
  have hgood : ∀ b ∈ B', ∃ i, τ < degInfluence (L.fB f b) d i := by
    intro b hb
    simp only [hB'def, UGInstance.goodNodes, Finset.mem_filter] at hb
    exact hb.2
  obtain ⟨b0, hb0⟩ := hB'ne
  obtain ⟨i0, -⟩ := hgood b0 hb0
  let lab : Fin L.nB → Fin L.R := fun b => if h : b ∈ B' then (hgood b h).choose else i0
  have hlab : ∀ b ∈ B', τ < degInfluence (L.fB f b) d (lab b) := by
    intro b hb
    simp only [lab, dif_pos hb]
    exact (hgood b hb).choose_spec
  let I : Fin L.nA → Fin L.R → ℝ := fun a k => degInfluence (f a) d k
  have hI0 : ∀ a k, 0 ≤ I a k := fun a k => degInf_nonneg _ _ _
  have hI1 : ∀ a k, I a k ≤ 1 := fun a k =>
    (degInf_le _ _ _).trans (cubeExp_sq_le_one _ (hf a))
  let Cand : Fin L.nA → Finset (Fin L.R) := fun a => Finset.univ.filter (fun k => τ / 2 ≤ I a k)
  let C' : Fin L.nA → Finset (Fin L.R) := fun a => if (Cand a).Nonempty then Cand a else {i0}
  have hC'pos : ∀ a, 0 < (C' a).card := by
    intro a
    by_cases h : (Cand a).Nonempty
    · simp only [C', if_pos h]; exact Finset.card_pos.mpr h
    · simp only [C', if_neg h]; simp
  have hCand : ∀ a, ((Cand a).card : ℝ) * (τ / 2) ≤ d := by
    intro a
    have h1 : ((Cand a).card : ℝ) * (τ / 2) ≤ ∑ k ∈ Cand a, I a k := by
      have := Finset.card_nsmul_le_sum (Cand a) (fun k => I a k) (τ / 2)
        (fun k hk => by simp only [Cand, Finset.mem_filter] at hk; exact hk.2)
      simpa [nsmul_eq_mul] using this
    have h2 : ∑ k ∈ Cand a, I a k ≤ ∑ k, I a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hI0 a k)
    have h3 : ∑ k, I a k ≤ d := (sum_degInf_le (f a) d).trans (by
      have := cubeExp_sq_le_one _ (hf a)
      have : (0 : ℝ) ≤ d := by positivity
      nlinarith)
    linarith
  obtain ⟨⟨dA, hdA⟩, ⟨dB, hdB⟩⟩ := hreg
  let t : Fin L.nA → Fin L.nB → Fin L.R := fun a b => (L.perm (a, b)).symm (lab b)
  let N : Fin L.nB → Finset (Fin L.nA) := fun b => Finset.univ.filter (fun a => (a, b) ∈ L.E)
  let G : Fin L.nB → Finset (Fin L.nA) := fun b => (N b).filter (fun a => τ / 2 ≤ I a (t a b))
  have hNcard : ∀ b, (N b).card = dB := fun b => (card_nbrB L b).trans (hdB b)
  have hG : ∀ b ∈ B', (dB : ℝ) * (τ / 2) ≤ (G b).card := by
    intro b hb
    have h1 := (hlab b hb).trans_le (degInf_fB_le L f b d (lab b))
    rw [hdB] at h1
    have hdBpos : (0 : ℝ) < dB := by
      by_contra h
      push Not at h
      have : (dB : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      rw [this, div_zero] at h1
      linarith
    rw [lt_div_iff₀ hdBpos] at h1
    have hsplit := Finset.sum_filter_add_sum_filter_not (N b) (fun a => τ / 2 ≤ I a (t a b))
      (fun a => I a (t a b))
    have hA : ∑ a ∈ G b, I a (t a b) ≤ (G b).card := by
      have := Finset.sum_le_card_nsmul (G b) (fun a => I a (t a b)) 1 (fun a _ => hI1 a _)
      simpa using this
    have hB : ∑ a ∈ (N b).filter (fun a => ¬ τ / 2 ≤ I a (t a b)), I a (t a b) ≤
        ((N b).filter (fun a => ¬ τ / 2 ≤ I a (t a b))).card * (τ / 2) := by
      have := Finset.sum_le_card_nsmul ((N b).filter (fun a => ¬ τ / 2 ≤ I a (t a b)))
        (fun a => I a (t a b)) (τ / 2) (fun a ha => by
          simp only [Finset.mem_filter, not_le] at ha; exact ha.2.le)
      simpa [nsmul_eq_mul] using this
    have hNc : (((N b).filter (fun a => ¬ τ / 2 ≤ I a (t a b))).card : ℝ) ≤ dB := by
      rw [← hNcard b]; exact_mod_cast Finset.card_filter_le _ _
    have : ∑ a ∈ N b, I a (t a b) = ∑ a ∈ Finset.univ.filter (fun a => (a, b) ∈ L.E),
        degInfluence (f a) d ((L.perm (a, b)).symm (lab b)) := rfl
    have hτ2 : 0 ≤ τ / 2 := by positivity
    nlinarith
  -- edge count
  have hEcard : (L.E.card : ℝ) = L.nB * dB := by
    have := sum_E_byB L (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [this]; simp_rw [card_nbrB, hdB]; simp
  -- the labelings
  let P := Fintype.piFinset C'
  let Λ : (Fin L.nA → Fin L.R) → L.Labeling := fun c => ⟨c, lab⟩
  have hsat : ∀ c, ((L.E.filter (fun e => L.Sat (Λ c) e)).card : ℝ) =
      ∑ b, ∑ a ∈ N b, (if c a = t a b then (1 : ℝ) else 0) := by
    intro c
    rw [Finset.card_filter, Nat.cast_sum, sum_E_byB]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [UGInstance.Sat, Λ, t, ← Equiv.eq_symm_apply]
    push_cast; rfl
  obtain ⟨Pn, hPn⟩ : ∃ Pn : ℕ, Pn = ∏ a, (C' a).card := ⟨_, rfl⟩
  have hPpos : (0 : ℝ) < Pn := by
    have : 0 < Pn := hPn ▸ Finset.prod_pos fun a _ => hC'pos a
    exact_mod_cast this
  have hPcard : P.card = Pn := by rw [hPn]; exact Fintype.card_piFinset C'
  -- lower bound on the total
  have hcnt : ∀ b ∈ B', ∀ a ∈ G b,
      Pn * τ / (2 * d) ≤ ∑ c ∈ P, (if c a = t a b then (1 : ℝ) else 0) := by
    intro b hb a ha
    have htC : t a b ∈ Cand a := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    have hCne : (Cand a).Nonempty := ⟨_, htC⟩
    have hC'eq : C' a = Cand a := by simp only [C', if_pos hCne]
    have hcf := count_fix C' a (t a b) (hC'eq ▸ htC)
    rw [Finset.sum_boole]
    have hcf' : ((P.filter (fun c => c a = t a b)).card : ℝ) * (Cand a).card = Pn := by
      rw [← hC'eq, hPn]; exact_mod_cast hcf
    have hcpos : (0 : ℝ) < (Cand a).card := by exact_mod_cast Finset.card_pos.mpr hCne
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have := hCand a
    rw [div_le_iff₀ (by positivity)]
    have hx : (0 : ℝ) ≤ (P.filter (fun c => c a = t a b)).card := Nat.cast_nonneg _
    nlinarith
  have htot : Pn * ε * τ ^ 2 * L.E.card / (4 * d) ≤
      ∑ c ∈ P, ((L.E.filter (fun e => L.Sat (Λ c) e)).card : ℝ) := by
    simp_rw [hsat]
    rw [Finset.sum_comm]
    have hstep1 : ∑ b, ∑ c ∈ P, ∑ a ∈ N b, (if c a = t a b then (1 : ℝ) else 0) ≥
        ∑ b ∈ B', ∑ a ∈ G b, Pn * τ / (2 * d) := by
      calc ∑ b, ∑ c ∈ P, ∑ a ∈ N b, (if c a = t a b then (1 : ℝ) else 0)
          = ∑ b, ∑ a ∈ N b, ∑ c ∈ P, (if c a = t a b then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ ≥ ∑ b ∈ B', ∑ a ∈ N b, ∑ c ∈ P, (if c a = t a b then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => ?_
            exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => by split_ifs <;> norm_num
        _ ≥ ∑ b ∈ B', ∑ a ∈ G b, ∑ c ∈ P, (if c a = t a b then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun b _ => ?_
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ => ?_
            exact Finset.sum_nonneg fun c _ => by split_ifs <;> norm_num
        _ ≥ ∑ b ∈ B', ∑ a ∈ G b, Pn * τ / (2 * d) := by
            refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun a ha => hcnt b hb a ha
    have hstep2 : ∑ b ∈ B', ∑ a ∈ G b, (Pn * τ / (2 * d) : ℝ) ≥
        ∑ b ∈ B', (dB * (τ / 2)) * (Pn * τ / (2 * d)) := by
      refine Finset.sum_le_sum fun b hb => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      exact mul_le_mul_of_nonneg_right (hG b hb) (div_nonneg (mul_nonneg hPpos.le hτ.le) (by linarith))
    rw [Finset.sum_const, nsmul_eq_mul] at hstep2
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hB'ge : ε * L.nB ≤ (B'.card : ℝ) := hcon.le
    have hfin : Pn * ε * τ ^ 2 * L.E.card / (4 * d) ≤
        (B'.card : ℝ) * ((dB * (τ / 2)) * (Pn * τ / (2 * d))) := by
      rw [hEcard]
      have e1 : (Pn : ℝ) * ε * τ ^ 2 * (L.nB * dB) / (4 * d) =
          (ε * L.nB) * ((dB * (τ / 2)) * (Pn * τ / (2 * d))) := by field_simp; ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right hB'ge (by positivity)
    linarith
  -- upper bound from NO
  have hup : ∑ c ∈ P, ((L.E.filter (fun e => L.Sat (Λ c) e)).card : ℝ) <
      ∑ c ∈ P, ε * τ ^ 2 / (8 * d) * (L.E.card : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · rw [← Finset.card_pos, hPcard]; exact_mod_cast hPpos
    · intro c _; exact hNo (Λ c)
  rw [Finset.sum_const, nsmul_eq_mul, hPcard] at hup
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hE0 : (0 : ℝ) ≤ L.E.card := by positivity
  have : (Pn : ℝ) * (ε * τ ^ 2 / (8 * d) * L.E.card) = Pn * ε * τ ^ 2 * L.E.card / (4 * d) / 2 := by
    field_simp; ring
  have hpos : 0 ≤ Pn * ε * τ ^ 2 * L.E.card / (4 * d) := by positivity
  linarith

end NSWUGHard.Red.Decode_pf

open NSWUGHard NSWUGHard.UGInstance in
theorem solution (L : UGInstance) (hreg : L.IsBiregular) (ε τ : ℝ) (d : ℕ) (hε0 : 0 < ε)
    (hτ : 0 < τ) (hd : 1 ≤ d) (hNo : L.No (ε * τ ^ 2 / (8 * d)))
    (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (hf : ∀ a x, 0 ≤ f a x ∧ f a x ≤ 1) :
    ((L.goodNodes f d τ).card : ℝ) ≤ ε * (L.nB : ℝ) :=
  NSWUGHard.Red.Decode_pf.decode_main L hreg ε τ d hε0 hτ hd hNo f hf
