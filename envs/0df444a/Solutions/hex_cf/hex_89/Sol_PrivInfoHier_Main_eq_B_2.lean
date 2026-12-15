-- Prove2me | solution 1 for PrivInfoHier.Main.eq_B_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:25:11.873591+00:00
-- url     : https://prove2.me/submissions/f9736761-128a-43c3-b143-0d7968c27c21

import Mathlib
import Definitions.hex_de.hex_04.Def_PrivInfoHier_Main_Model
import Definitions.hex_5a.hex_c6.Def_PrivInfoHier_Main_Filter
import Definitions.hex_0b.hex_b9.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open PrivInfoHier.Main

set_option linter.unusedSectionVars false

namespace P2MAux

variable {𝒳 ℛ 𝒴 : Type} [MeasurableSpace ℛ] [MeasurableSpace 𝒴]

def pref (n : ℕ) (p : Path ℛ 𝒴) : Hist ℛ 𝒴 n := fun j => p j

lemma measurable_pref (n : ℕ) : Measurable (pref (ℛ := ℛ) (𝒴 := 𝒴) n) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

instance (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) :
    IsProbabilityMeasure (interLaw P A x) := by
  unfold interLaw; infer_instance

lemma marginal_zero (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) :
    (interLaw P A x).map (fun ω => ω 0) = roundKernel P A x 0 isEmptyElim := by
  unfold interLaw Kernel.trajMeasure
  have h0 : (fun ω : Path ℛ 𝒴 => ω 0) =
      (fun y : (Π i : Finset.Iic 0, ℛ × 𝒴) => y ⟨0, by simp⟩) ∘ Preorder.frestrictLe 0 := rfl
  have hg : Measurable (fun y : (Π i : Finset.Iic 0, ℛ × 𝒴) => y ⟨0, by simp⟩) := by fun_prop
  rw [h0, ← Measure.map_map hg (Preorder.measurable_frestrictLe 0),
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0)]
  simp only [Kernel.traj_map_frestrictLe]
  rw [Kernel.partialTraj_self, Measure.id_comp, Measure.map_map hg (by fun_prop)]
  have : ((fun y : (Π i : Finset.Iic 0, ℛ × 𝒴) => y ⟨0, by simp⟩) ∘
      ⇑(MeasurableEquiv.piUnique fun i : Finset.Iic 0 => ℛ × 𝒴).symm) = id := by
    funext x; rfl
  rw [this, Measure.map_id]

lemma lintegral_pair_succ (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) (m : ℕ)
    (f : Hist ℛ 𝒴 (m + 1) × (ℛ × 𝒴) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (pref (m + 1) ω, ω (m + 1)) ∂(interLaw P A x) =
      ∫⁻ ω, ∫⁻ y, f (pref (m + 1) ω, y)
        ∂(roundKernel P A x (m + 1) (pref (m + 1) ω)) ∂(interLaw P A x) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => ℛ × 𝒴) (μ₀ := roundKernel P A x 0 isEmptyElim) (κ := stepKernel P A x) (a := m)
  have h' : ((interLaw P A x).map (Preorder.frestrictLe m)) ⊗ₘ stepKernel P A x m =
      (interLaw P A x).map (fun x => (Preorder.frestrictLe m x, x (m + 1))) := h
  clear h
  set μ := interLaw P A x with hμ
  have hmt : Measurable (toHist (ℛ := ℛ) (𝒴 := 𝒴) m) := measurable_toHist m
  have h1 : ∫⁻ ω, f (pref (m + 1) ω, ω (m + 1)) ∂μ =
      ∫⁻ z, f (toHist m z.1, z.2) ∂(μ.map (fun x => (Preorder.frestrictLe m x, x (m + 1)))) := by
    rw [lintegral_map]
    · rfl
    · exact hf.comp (hmt.comp measurable_fst |>.prodMk measurable_snd)
    · exact (Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply _)
  rw [h1, ← h', Measure.lintegral_compProd]
  · rw [lintegral_map]
    · rfl
    · exact (hf.comp (hmt.comp measurable_fst |>.prodMk measurable_snd)).lintegral_kernel_prod_right'
    · exact Preorder.measurable_frestrictLe m
  · exact hf.comp (hmt.comp measurable_fst |>.prodMk measurable_snd)

lemma lintegral_pair (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) (n : ℕ)
    (f : Hist ℛ 𝒴 n × (ℛ × 𝒴) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (pref n ω, ω n) ∂(interLaw P A x) =
      ∫⁻ ω, ∫⁻ y, f (pref n ω, y)
        ∂(roundKernel P A x n (pref n ω)) ∂(interLaw P A x) := by
  cases n with
  | zero =>
    have hp : ∀ ω : Path ℛ 𝒴, pref 0 ω = isEmptyElim := fun ω => funext fun t => t.elim0
    simp only [hp]
    rw [lintegral_const, measure_univ, mul_one]
    have : ∫⁻ ω, f (isEmptyElim, ω 0) ∂(interLaw P A x) =
        ∫⁻ y, f (isEmptyElim, y) ∂((interLaw P A x).map (fun ω => ω 0)) := by
      rw [lintegral_map]
      · exact hf.comp (measurable_const.prodMk measurable_id)
      · exact measurable_pi_apply 0
    rw [this, marginal_zero]
  | succ m => exact lintegral_pair_succ P A x m f hf

/-- probability of a prefix event intersected with a next-round event -/
lemma measure_pref_inter (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) (n : ℕ)
    (S : Set (Hist ℛ 𝒴 n)) (hS : MeasurableSet S) (B : Set (ℛ × 𝒴)) (hB : MeasurableSet B) :
    interLaw P A x (pref n ⁻¹' S ∩ {p | p n ∈ B}) =
      ∫⁻ ω in pref n ⁻¹' S, roundKernel P A x n (pref n ω) B ∂(interLaw P A x) := by
  have hf : Measurable (fun z : Hist ℛ 𝒴 n × (ℛ × 𝒴) =>
      S.indicator (fun _ => (1:ℝ≥0∞)) z.1 * B.indicator (fun _ => (1:ℝ≥0∞)) z.2) :=
    ((measurable_const.indicator hS).comp measurable_fst).mul
      ((measurable_const.indicator hB).comp measurable_snd)
  have hmS : MeasurableSet (pref (ℛ := ℛ) (𝒴 := 𝒴) n ⁻¹' S) := measurable_pref n hS
  have e1 : interLaw P A x (pref n ⁻¹' S ∩ {p | p n ∈ B}) =
      ∫⁻ ω, S.indicator (fun _ => (1:ℝ≥0∞)) (pref n ω) * B.indicator (fun _ => (1:ℝ≥0∞)) (ω n) ∂(interLaw P A x) := by
    have hset : MeasurableSet (pref n ⁻¹' S ∩ {p : Path ℛ 𝒴 | p n ∈ B}) :=
      hmS.inter (measurable_pi_apply n hB)
    rw [← lintegral_indicator_one hset]
    congr 1; funext ω
    by_cases h1 : pref n ω ∈ S <;> by_cases h2 : ω n ∈ B <;>
      simp [Set.indicator, h1, h2]
  rw [e1, lintegral_pair P A x n _ hf, ← lintegral_indicator hmS]
  congr 1; funext ω
  by_cases h1 : pref n ω ∈ S
  · simp only [h1, Set.indicator_of_mem, one_mul, Set.mem_preimage]
    rw [lintegral_indicator_const hB, one_mul]
  · simp [Set.indicator, h1]


section B1

variable {𝒳 ℛ : Type} [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1)

lemma bernE_apply (b : Bool) :
    bernE θ {b} = if b then ENNReal.ofReal θ.1 else ENNReal.ofReal (1 - θ.1) := by
  cases b <;> simp [bernE, Measure.add_apply, Measure.smul_apply]

lemma b1Rule_law_e (n : ℕ) (hr : Hist ℛ (B1Out 𝒳) n × ℛ) (x : 𝒳) (b : Bool) :
    (b1Rule 𝒳 ℛ θ n hr).law x {c | c.e = b} = bernE θ {b} := by
  have h1 : ∀ x, (mSafe 𝒳 θ).law x {c | c.e = b} = bernE θ {b} := by
    intro x
    simp only [mSafe]
    rw [Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top)]
    congr 1
  have h2 : ∀ x, (mUnsafe 𝒳 θ).law x {c | c.e = b} = bernE θ {b} := by
    intro x
    simp only [mUnsafe]
    rw [Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top)]
    congr 1
  cases n with
  | zero => exact h1 x
  | succ k =>
    simp only [b1Rule]
    split_ifs
    · exact h2 x
    · exact h1 x

lemma round_e (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (n : ℕ) (h : Hist ℛ (B1Out 𝒳) n)
    (b : Bool) :
    roundKernel (b1Process 𝒳 ℛ θ) A x n h {y | y.2.e = b} = bernE θ {b} := by
  have hA := A.isMarkov n
  unfold roundKernel
  have hB : MeasurableSet {y : ℛ × B1Out 𝒳 | y.2.e = b} :=
    measurable_snd (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.e = b}))
  rw [Kernel.compProd_apply hB]
  have : ∀ r : ℛ, mechKernel (b1Process 𝒳 ℛ θ) x n (h, r) (Prod.mk r ⁻¹' {y | y.2.e = b})
      = bernE θ {b} := by
    intro r
    exact b1Rule_law_e θ n (h, r) x b
  simp only [this, lintegral_const, measure_univ, mul_one]

def G (n : ℕ) : Set (Path ℛ (B1Out 𝒳)) := {p | ∀ k < n, (p k).2.e = false}

def SG (n : ℕ) : Set (Hist ℛ (B1Out 𝒳) n) := {h | ∀ j, (h j).2.e = false}

lemma measurableSet_SG (n : ℕ) : MeasurableSet (SG (𝒳 := 𝒳) (ℛ := ℛ) n) := by
  have : SG (𝒳 := 𝒳) (ℛ := ℛ) n = ⋂ j, (fun h : Hist ℛ (B1Out 𝒳) n => (h j).2) ⁻¹' {c | c.e = false} := by
    ext h; simp [SG]
  rw [this]
  exact MeasurableSet.iInter fun j =>
    (measurable_snd.comp (measurable_pi_apply j)) (MeasurableSpace.measurableSet_top)

lemma G_eq_pref (n : ℕ) : G (𝒳 := 𝒳) (ℛ := ℛ) n = pref n ⁻¹' SG n := by
  ext p
  simp only [G, SG, pref, Set.mem_ofPred_eq, Set.mem_preimage]
  exact ⟨fun h j => h j j.2, fun h k hk => h ⟨k, hk⟩⟩

lemma measurableSet_G (n : ℕ) : MeasurableSet (G (𝒳 := 𝒳) (ℛ := ℛ) n) := by
  rw [G_eq_pref]; exact measurable_pref n (measurableSet_SG n)

lemma measure_G_inter (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (n : ℕ) (b : Bool) :
    interLaw (b1Process 𝒳 ℛ θ) A x (G n ∩ {p | (p n).2.e = b}) =
      bernE θ {b} * interLaw (b1Process 𝒳 ℛ θ) A x (G n) := by
  have hB : MeasurableSet {y : ℛ × B1Out 𝒳 | y.2.e = b} :=
    measurable_snd (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.e = b}))
  have := measure_pref_inter (b1Process 𝒳 ℛ θ) A x n (SG n) (measurableSet_SG n) _ hB
  rw [← G_eq_pref] at this
  simp only [Set.mem_ofPred_eq] at this
  rw [this]
  simp only [round_e]
  rw [setLIntegral_const]

lemma measure_G (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (n : ℕ) :
    interLaw (b1Process 𝒳 ℛ θ) A x (G n) = ENNReal.ofReal ((1 - θ.1) ^ n) := by
  induction n with
  | zero =>
    have : G (𝒳 := 𝒳) (ℛ := ℛ) 0 = Set.univ := by ext p; simp [G]
    rw [this, measure_univ]; simp
  | succ n ih =>
    have : G (𝒳 := 𝒳) (ℛ := ℛ) (n + 1) = G n ∩ {p | (p n).2.e = false} := by
      ext p; simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨fun k hk => h k (by omega), h n (by omega)⟩
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h1 k hk
        · exact h2
    rw [this, measure_G_inter, ih, bernE_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by linarith [θ.2.2]), pow_succ, mul_comm]

end B1


section TMsec

variable {𝒳 ℛ : Type} [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1)

lemma mSafe_ne_mUnsafe (x : 𝒳) : mSafe 𝒳 θ ≠ mUnsafe 𝒳 θ := by
  intro h
  have h1 := congrArg (fun m : Mechanism 𝒳 (B1Out 𝒳) => m.law x {c | c.db = none}) h
  simp only [mSafe, mUnsafe] at h1
  rw [Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top),
    Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top)] at h1
  have e1 : (fun e : Bool => (⟨none, e⟩ : B1Out 𝒳)) ⁻¹' {c | c.db = none} = Set.univ := by
    ext; simp
  have e2 : (fun e : Bool => (⟨some x, e⟩ : B1Out 𝒳)) ⁻¹' {c | c.db = none} = ∅ := by
    ext; simp
  rw [e1, e2, measure_univ, measure_empty] at h1
  exact one_ne_zero h1

lemma realisedMech_succ (k : ℕ) (p : Path ℛ (B1Out 𝒳)) :
    realisedMech (b1Process 𝒳 ℛ θ) (k + 1) p = if (p k).2.e then mUnsafe 𝒳 θ else mSafe 𝒳 θ := rfl

lemma mem_unsafe_iff (x : 𝒳) (p : Path ℛ (B1Out 𝒳)) (k : ℕ) :
    realisedMech (b1Process 𝒳 ℛ θ) k p = mUnsafe 𝒳 θ ↔ ∃ j, k = j + 1 ∧ (p j).2.e = true := by
  cases k with
  | zero =>
    have : ¬ ∃ j, (0:ℕ) = j + 1 ∧ (p j).2.e = true := by
      rintro ⟨j, hj, _⟩; omega
    simp only [this, iff_false]
    exact mSafe_ne_mUnsafe θ x
  | succ k =>
    rw [realisedMech_succ]
    constructor
    · intro h
      refine ⟨k, rfl, ?_⟩
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      rw [hc] at h
      exact mSafe_ne_mUnsafe θ x h
    · rintro ⟨j, hj, he⟩
      cases hj
      simp [he]

lemma TM_eq_succ_iff (x : 𝒳) (p : Path ℛ (B1Out 𝒳)) (t : ℕ) :
    TM 𝒳 ℛ θ p = t + 1 ↔ p ∈ G t ∩ {p | (p t).2.e = true} := by
  unfold TM
  set s := {k : ℕ | realisedMech (b1Process 𝒳 ℛ θ) k p = mUnsafe 𝒳 θ} with hs
  have hmem : ∀ k, k ∈ s ↔ ∃ j, k = j + 1 ∧ (p j).2.e = true := fun k => mem_unsafe_iff θ x p k
  simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hne : s.Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, Nat.sInf_empty] at h; omega
    have hin := Nat.sInf_mem hne
    rw [h, hmem] at hin
    obtain ⟨j, hj, he⟩ := hin
    have hjt : j = t := by omega
    subst hjt
    refine ⟨fun k hk => ?_, he⟩
    have hnot : k + 1 ∉ s := Nat.notMem_of_lt_sInf (by omega)
    rw [hmem] at hnot
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    exact hnot ⟨k, rfl, hc⟩
  · rintro ⟨h1, h2⟩
    have hin : t + 1 ∈ s := (hmem _).2 ⟨t, rfl, h2⟩
    apply le_antisymm (Nat.sInf_le hin)
    apply le_csInf ⟨_, hin⟩
    intro m hm
    rw [hmem] at hm
    obtain ⟨j, rfl, hj⟩ := hm
    by_contra hc
    have := h1 j (by omega)
    rw [this] at hj; exact Bool.false_ne_true hj

lemma TM_le_sub (x : 𝒳) (t : ℕ) :
    {p : Path ℛ (B1Out 𝒳) | TM 𝒳 ℛ θ p ≤ t} ⊆ (G t)ᶜ ∪ ⋂ n, G n := by
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  by_cases hg : p ∈ G t
  · right
    simp only [Set.mem_iInter]
    intro n
    simp only [G, Set.mem_ofPred_eq]
    intro k hk
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    have hin : k + 1 ∈ {k : ℕ | realisedMech (b1Process 𝒳 ℛ θ) k p = mUnsafe 𝒳 θ} :=
      (mem_unsafe_iff θ x p _).2 ⟨k, rfl, hc⟩
    have hsm := Nat.sInf_mem ⟨_, hin⟩
    rw [Set.mem_ofPred_eq, mem_unsafe_iff θ x] at hsm
    obtain ⟨j, hj, hje⟩ := hsm
    unfold TM at hp
    rw [hj] at hp
    have := hg j (by omega)
    rw [this] at hje; exact Bool.false_ne_true hje
  · left; exact hg

lemma compl_G_sub (x : 𝒳) (t : ℕ) :
    (G t)ᶜ ⊆ {p : Path ℛ (B1Out 𝒳) | TM 𝒳 ℛ θ p ≤ t} := by
  intro p hp
  simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Bool.not_eq_false] at hp
  obtain ⟨k, hk, he⟩ := hp
  have hin : k + 1 ∈ {k : ℕ | realisedMech (b1Process 𝒳 ℛ θ) k p = mUnsafe 𝒳 θ} :=
    (mem_unsafe_iff θ x p _).2 ⟨k, rfl, he⟩
  simp only [Set.mem_ofPred_eq, TM]
  exact (Nat.sInf_le hin).trans (by omega)

lemma measure_iInter_G (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) :
    interLaw (b1Process 𝒳 ℛ θ) A x (⋂ n, G n) = 0 := by
  have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - θ.1) ^ n)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [θ.2.2]) (by linarith [θ.2.1]))
  apply le_antisymm _ (zero_le)
  apply ge_of_tendsto' ht
  intro n
  rw [← measure_G θ A x n]
  exact measure_mono (Set.iInter_subset _ n)

lemma measure_TM_le (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (t : ℕ) :
    interLaw (b1Process 𝒳 ℛ θ) A x {p | TM 𝒳 ℛ θ p ≤ t} = ENNReal.ofReal (1 - (1 - θ.1) ^ t) := by
  have hc : interLaw (b1Process 𝒳 ℛ θ) A x (G t)ᶜ = ENNReal.ofReal (1 - (1 - θ.1) ^ t) := by
    rw [prob_compl_eq_one_sub (measurableSet_G t), measure_G,
      ENNReal.ofReal_sub _ (pow_nonneg (by linarith [θ.2.2]) _), ENNReal.ofReal_one]
  apply le_antisymm
  · calc _ ≤ interLaw (b1Process 𝒳 ℛ θ) A x ((G t)ᶜ ∪ ⋂ n, G n) := measure_mono (TM_le_sub θ x t)
      _ ≤ interLaw (b1Process 𝒳 ℛ θ) A x (G t)ᶜ + interLaw (b1Process 𝒳 ℛ θ) A x (⋂ n, G n) :=
          measure_union_le _ _
      _ = _ := by rw [measure_iInter_G, add_zero, hc]
  · rw [← hc]; exact measure_mono (compl_G_sub θ x t)

lemma measure_TM_eq (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (t : ℕ) :
    interLaw (b1Process 𝒳 ℛ θ) A x {p | TM 𝒳 ℛ θ p = t + 1} = ENNReal.ofReal ((1 - θ.1) ^ t * θ.1) := by
  have : {p : Path ℛ (B1Out 𝒳) | TM 𝒳 ℛ θ p = t + 1} = G t ∩ {p | (p t).2.e = true} := by
    ext p; exact TM_eq_succ_iff θ x p t
  rw [this, measure_G_inter, measure_G, bernE_apply]
  simp only [↓reduceIte]
  rw [← ENNReal.ofReal_mul θ.2.1.le, mul_comm]

lemma quantile_TM (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    quantile (interLaw (b1Process 𝒳 ℛ θ) A x) (TM 𝒳 ℛ θ) u
      = ((⌈Real.log (1 - u) / Real.log (1 - θ.1)⌉₊ : ℕ) : ℝ≥0∞) := by
  unfold quantile
  simp only [measure_TM_le]
  set c := Real.log (1 - u) / Real.log (1 - θ.1) with hc
  have hθ1 : 0 < 1 - θ.1 := by linarith [θ.2.2]
  have hlθ : Real.log (1 - θ.1) < 0 := Real.log_neg hθ1 (by linarith [θ.2.1])
  have key : ∀ t : ℕ, ENNReal.ofReal u ≤ ENNReal.ofReal (1 - (1 - θ.1) ^ t) ↔ c ≤ t := by
    intro t
    rw [ENNReal.ofReal_le_ofReal_iff (by
      have : (1 - θ.1) ^ t ≤ 1 := pow_le_one₀ hθ1.le (by linarith [θ.2.1])
      linarith)]
    rw [hc, div_le_iff_of_neg hlθ]
    have hp : 0 < (1 - θ.1) ^ t := pow_pos hθ1 t
    rw [← Real.log_pow, Real.log_le_log_iff hp (by linarith)]
    constructor <;> intro h <;> linarith
  simp only [key]
  apply le_antisymm
  · exact iInf₂_le ⌈c⌉₊ (Nat.le_ceil c)
  · exact le_iInf₂ fun t ht => Nat.cast_le.2 (Nat.ceil_le.2 ht)

end TMsec

end P2MAux

theorem solution (𝒳 ℛ : Type) [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1)
    (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) :
    (∀ t : ℕ, interLaw (b1Process 𝒳 ℛ θ) A x {p | TM 𝒳 ℛ θ p = t + 1}
        = ENNReal.ofReal ((1 - θ.1) ^ t * θ.1)) ∧
    (∀ t : ℕ, interLaw (b1Process 𝒳 ℛ θ) A x {p | TM 𝒳 ℛ θ p ≤ t}
        = ENNReal.ofReal (1 - (1 - θ.1) ^ t)) ∧
    (∀ u : ℝ, 0 ≤ u → u < 1 →
      quantile (interLaw (b1Process 𝒳 ℛ θ) A x) (TM 𝒳 ℛ θ) u
          = ((⌈Real.log (1 - u) / Real.log (1 - θ.1)⌉₊ : ℕ) : ℝ≥0∞) ∧
        ENNReal.ofReal (Real.log (1 - u) / Real.log (1 - θ.1))
          ≤ quantile (interLaw (b1Process 𝒳 ℛ θ) A x) (TM 𝒳 ℛ θ) u) := by
  refine ⟨P2MAux.measure_TM_eq θ A x, P2MAux.measure_TM_le θ A x, fun u hu0 hu1 => ?_⟩
  rw [P2MAux.quantile_TM θ A x u hu0 hu1]
  refine ⟨rfl, ?_⟩
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
