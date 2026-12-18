-- Prove2me | solution 1 for QVolKLS.Supplement.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:59:03.659372+00:00
-- url     : https://prove2.me/submissions/43521b7b-95e5-495d-99e1-4e6771534d99

import Definitions.hex_9c.hex_3f.Def_QVolKLS_Supplement_GeneralWarmSpectrum

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QVolKLS.Supplement
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ThmThreeOne

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {P : Kernel X X} [IsMarkovKernel P]

/-! ### A. The Markov operator `T f (x) = ∫ f d(P x)` -/

lemma ae_ae_of_ae (hinv : Kernel.Invariant P π) {p : X → Prop} (h : ∀ᵐ y ∂π, p y) :
    ∀ᵐ x ∂π, ∀ᵐ y ∂(P x), p y := by
  rw [ae_iff] at h
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null h
  have h1 : ∫⁻ x, P x N ∂π = 0 := by
    rw [← Measure.bind_apply hNm (Kernel.aemeasurable P)]
    rw [hinv.def]; exact hN0
  rw [lintegral_eq_zero_iff (Kernel.measurable_coe P hNm)] at h1
  filter_upwards [h1] with x hx
  rw [ae_iff]
  exact measure_mono_null hsub hx

lemma kernelApply_congr (hinv : Kernel.Invariant P π) {f g : X → ℂ} (h : f =ᵐ[π] g) :
    kernelApply P f =ᵐ[π] kernelApply P g := by
  filter_upwards [ae_ae_of_ae hinv h] with x hx
  exact integral_congr_ae hx

lemma aesm_kernelApply (hinv : Kernel.Invariant P π) {f : X → ℂ}
    (hf : AEStronglyMeasurable f π) : AEStronglyMeasurable (kernelApply P f) π := by
  refine ⟨kernelApply P (hf.mk f), ?_, kernelApply_congr hinv hf.ae_eq_mk⟩
  exact hf.stronglyMeasurable_mk.integral_kernel (κ := P)

lemma lintegral_kernel (hinv : Kernel.Invariant P π) {g : X → ℝ≥0∞} (hg : AEMeasurable g π) :
    ∫⁻ x, ∫⁻ y, g y ∂(P x) ∂π = ∫⁻ y, g y ∂π := by
  have hg' : AEMeasurable g (π.bind P) := by rw [hinv.def]; exact hg
  rw [← Measure.lintegral_bind (Kernel.aemeasurable P) hg', hinv.def]

lemma sq_lintegral_le {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ≥0∞}
    (hg : AEMeasurable g μ) : (∫⁻ y, g y ∂μ) ^ (2 : ℝ) ≤ ∫⁻ y, g y ^ (2 : ℝ) ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) (by
    rw [Real.holderConjugate_iff]; norm_num) hg (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have h2 : (∫⁻ y, g y ∂μ) ≤ (∫⁻ y, g y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by simpa using h
  calc (∫⁻ y, g y ∂μ) ^ (2 : ℝ) ≤ ((∫⁻ y, g y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h2 (by norm_num)
    _ = ∫⁻ y, g y ^ (2 : ℝ) ∂μ := by
        rw [← ENNReal.rpow_mul]; norm_num

lemma lintegral_sq_kernelApply_le (hinv : Kernel.Invariant P π) {f : X → ℂ}
    (hf : StronglyMeasurable f) :
    ∫⁻ x, ‖kernelApply P f x‖ₑ ^ (2 : ℝ) ∂π ≤ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂π := by
  calc ∫⁻ x, ‖kernelApply P f x‖ₑ ^ (2 : ℝ) ∂π
      ≤ ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(P x) ∂π := by
        refine lintegral_mono fun x => ?_
        calc ‖kernelApply P f x‖ₑ ^ (2 : ℝ) ≤ (∫⁻ y, ‖f y‖ₑ ∂(P x)) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by norm_num)
          _ ≤ ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(P x) := sq_lintegral_le hf.enorm.aemeasurable
    _ = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂π :=
        lintegral_kernel hinv (hf.enorm.pow_const _).aemeasurable

lemma eLpNorm_kernelApply_le (hinv : Kernel.Invariant P π) {f : X → ℂ}
    (hf : AEStronglyMeasurable f π) : eLpNorm (kernelApply P f) 2 π ≤ eLpNorm f 2 π := by
  rw [eLpNorm_congr_ae (kernelApply_congr hinv hf.ae_eq_mk), eLpNorm_congr_ae hf.ae_eq_mk]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow (lintegral_sq_kernelApply_le hinv hf.stronglyMeasurable_mk)
    (by norm_num)

lemma memLp_kernelApply (hinv : Kernel.Invariant P π) {f : X → ℂ} (hf : MemLp f 2 π) :
    MemLp (kernelApply P f) 2 π :=
  ⟨aesm_kernelApply hinv hf.1, lt_of_le_of_lt (eLpNorm_kernelApply_le hinv hf.1) hf.2⟩

lemma norm_kernelApply_le {f : X → ℂ} {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (x : X) :
    ‖kernelApply P f x‖ ≤ C := by
  unfold kernelApply
  have := norm_integral_le_of_norm_le_const (μ := P x) (Filter.Eventually.of_forall hC)
  simpa using this

lemma kernelApply_const (c : ℂ) (x : X) : kernelApply P (fun _ => c) x = c := by
  simp [kernelApply]

lemma integrable_ae_kernel (hinv : Kernel.Invariant P π) {f : X → ℂ} (hf : Integrable f π) :
    ∀ᵐ x ∂π, Integrable f (P x) := by
  set g := hf.1.mk f with hg_def
  have hgm : StronglyMeasurable g := hf.1.stronglyMeasurable_mk
  have h1 : ∀ᵐ x ∂π, f =ᵐ[P x] g := ae_ae_of_ae hinv hf.1.ae_eq_mk
  have h2 : ∫⁻ x, ∫⁻ y, ‖g y‖ₑ ∂(P x) ∂π < ⊤ := by
    rw [lintegral_kernel hinv hgm.enorm.aemeasurable]
    have : ∫⁻ y, ‖g y‖ₑ ∂π = ∫⁻ y, ‖f y‖ₑ ∂π :=
      lintegral_congr_ae (hf.1.ae_eq_mk.mono fun x hx => by simp only [hg_def, hx])
    rw [this]; exact hf.2
  have h3 := ae_lt_top (hgm.enorm.lintegral_kernel (κ := P)) h2.ne
  filter_upwards [h1, h3] with x hx1 hx3
  refine ⟨hgm.aestronglyMeasurable.congr hx1.symm, ?_⟩
  unfold HasFiniteIntegral
  have : ∫⁻ y, ‖f y‖ₑ ∂(P x) = ∫⁻ y, ‖g y‖ₑ ∂(P x) :=
    lintegral_congr_ae (hx1.mono fun y hy => by simp only [hy])
  rw [this]; exact hx3

lemma kernelApply_add (hinv : Kernel.Invariant P π) {f g : X → ℂ} (hf : Integrable f π)
    (hg : Integrable g π) (a b : ℂ) :
    kernelApply P (fun y => a * f y + b * g y) =ᵐ[π]
      fun x => a * kernelApply P f x + b * kernelApply P g x := by
  filter_upwards [integrable_ae_kernel hinv hf, integrable_ae_kernel hinv hg] with x hfx hgx
  unfold kernelApply
  rw [integral_add (hfx.const_mul a) (hgx.const_mul b), integral_const_mul, integral_const_mul]

/-! ### B. Self-adjointness from reversibility -/

lemma compProd_swap (hrev : Kernel.IsReversible P π) :
    (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P := by
  refine MeasureTheory.ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    rw [Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod,
      Measure.compProd_apply_prod ht hs, Measure.compProd_apply_prod hs ht]
    exact (hrev ht hs)
  · rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ]

lemma integrable_fst_snd (hinv : Kernel.Invariant P π) {f : X → ℂ} (hf : MemLp f 2 π) :
    Integrable (fun p : X × X => ‖f p.1‖ ^ 2) (π ⊗ₘ P) ∧
      Integrable (fun p : X × X => ‖f p.2‖ ^ 2) (π ⊗ₘ P) := by
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) π := hf.integrable_norm_pow (by norm_num)
  constructor
  · have h : Integrable (fun x => ‖f x‖ ^ 2) ((π ⊗ₘ P).map Prod.fst) := by
      show Integrable _ (π ⊗ₘ P).fst
      rw [Measure.fst_compProd]; exact hf2
    exact (integrable_map_measure h.1 measurable_fst.aemeasurable).1 h
  · have h : Integrable (fun x => ‖f x‖ ^ 2) ((π ⊗ₘ P).map Prod.snd) := by
      show Integrable _ (π ⊗ₘ P).snd
      rw [Measure.snd_compProd]
      have : P ∘ₘ π = π := hinv.def
      rw [this]; exact hf2
    exact (integrable_map_measure h.1 measurable_snd.aemeasurable).1 h


lemma inner_selfAdjoint_sm (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    {f g : X → ℂ} (hfs : StronglyMeasurable f) (hgs : StronglyMeasurable g)
    (hf : MemLp f 2 π) (hg : MemLp g 2 π) :
    ∫ x, star (g x) * kernelApply P f x ∂π = ∫ x, star (kernelApply P g x) * f x ∂π := by
  set F : X × X → ℂ := fun p => star (g p.1) * f p.2 with hF_def
  have hFm : StronglyMeasurable F :=
    ((hgs.comp_measurable measurable_fst).star).mul (hfs.comp_measurable measurable_snd)
  obtain ⟨hg1, _⟩ := integrable_fst_snd hinv hg
  obtain ⟨_, hf2⟩ := integrable_fst_snd hinv hf
  have hFi : Integrable F (π ⊗ₘ P) := by
    refine Integrable.mono' (hg1.add hf2) hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [hF_def, norm_mul, norm_star, Pi.add_apply]
    nlinarith [sq_nonneg (‖g p.1‖ - ‖f p.2‖), norm_nonneg (g p.1), norm_nonneg (f p.2)]
  have hswap := compProd_swap hrev (P := P) (π := π)
  have hFi' : Integrable (F ∘ Prod.swap) (π ⊗ₘ P) := by
    have : Integrable F ((π ⊗ₘ P).map Prod.swap) := by rw [hswap]; exact hFi
    exact (integrable_map_measure (by rw [hswap]; exact hFm.aestronglyMeasurable)
      measurable_swap.aemeasurable).1 this
  have e1 : ∫ p, F p ∂(π ⊗ₘ P) = ∫ x, star (g x) * kernelApply P f x ∂π := by
    rw [Measure.integral_compProd hFi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hF_def, kernelApply]
    exact integral_const_mul _ _
  have e2 : ∫ p, F p ∂(π ⊗ₘ P) = ∫ p, (F ∘ Prod.swap) p ∂(π ⊗ₘ P) := by
    conv_lhs => rw [← hswap]
    exact integral_map measurable_swap.aemeasurable (by rw [hswap]; exact hFm.aestronglyMeasurable)
  have e3 : ∫ p, (F ∘ Prod.swap) p ∂(π ⊗ₘ P) = ∫ x, star (kernelApply P g x) * f x ∂π := by
    rw [Measure.integral_compProd hFi']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hF_def, Function.comp, Prod.fst_swap, Prod.snd_swap, kernelApply]
    rw [integral_mul_const]
    congr 1
    exact integral_conj
  rw [← e1, e2, e3]

lemma inner_selfAdjoint (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    {f g : X → ℂ} (hf : MemLp f 2 π) (hg : MemLp g 2 π) :
    ∫ x, star (g x) * kernelApply P f x ∂π = ∫ x, star (kernelApply P g x) * f x ∂π := by
  have hf' : MemLp (hf.1.mk f) 2 π := hf.ae_eq hf.1.ae_eq_mk
  have hg' : MemLp (hg.1.mk g) 2 π := hg.ae_eq hg.1.ae_eq_mk
  have key := inner_selfAdjoint_sm hinv hrev hf.1.stronglyMeasurable_mk
    hg.1.stronglyMeasurable_mk hf' hg'
  have hTf := kernelApply_congr hinv hf.1.ae_eq_mk
  have hTg := kernelApply_congr hinv hg.1.ae_eq_mk
  calc ∫ x, star (g x) * kernelApply P f x ∂π
      = ∫ x, star (hg.1.mk g x) * kernelApply P (hf.1.mk f) x ∂π := by
        refine integral_congr_ae ?_
        filter_upwards [hg.1.ae_eq_mk, hTf] with x h1 h2
        rw [h1, h2]
    _ = ∫ x, star (kernelApply P (hg.1.mk g) x) * hf.1.mk f x ∂π := key
    _ = ∫ x, star (kernelApply P g x) * f x ∂π := by
        refine integral_congr_ae ?_
        filter_upwards [hf.1.ae_eq_mk, hTg] with x h1 h2
        rw [h1, h2]


/-! ### C. Iterates -/

/-- The iterate `T^j`. -/
noncomputable def Tpow (P : Kernel X X) (j : ℕ) (f : X → ℂ) : X → ℂ := (kernelApply P)^[j] f

lemma Tpow_succ (j : ℕ) (f : X → ℂ) : Tpow P (j + 1) f = Tpow P j (kernelApply P f) := by
  simp [Tpow, Function.iterate_succ_apply]

lemma Tpow_succ' (j : ℕ) (f : X → ℂ) : Tpow P (j + 1) f = kernelApply P (Tpow P j f) := by
  simp [Tpow, Function.iterate_succ_apply']

lemma stronglyMeasurable_kernelApply {f : X → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (kernelApply P f) :=
  hf.integral_kernel (κ := P)

lemma stronglyMeasurable_Tpow {f : X → ℂ} (hf : StronglyMeasurable f) (j : ℕ) :
    StronglyMeasurable (Tpow P j f) := by
  induction j with
  | zero => simpa [Tpow] using hf
  | succ j ih => rw [Tpow_succ']; exact stronglyMeasurable_kernelApply ih

lemma norm_Tpow_le {f : X → ℂ} {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (j : ℕ) (x : X) :
    ‖Tpow P j f x‖ ≤ C := by
  induction j generalizing x with
  | zero => simpa [Tpow] using hC x
  | succ j ih => rw [Tpow_succ']; exact norm_kernelApply_le ih x

lemma memLp_Tpow (hinv : Kernel.Invariant P π) {f : X → ℂ} (hf : MemLp f 2 π) (j : ℕ) :
    MemLp (Tpow P j f) 2 π := by
  induction j with
  | zero => simpa [Tpow] using hf
  | succ j ih => rw [Tpow_succ']; exact memLp_kernelApply hinv ih

lemma Tpow_congr (hinv : Kernel.Invariant P π) {f g : X → ℂ} (h : f =ᵐ[π] g) (j : ℕ) :
    Tpow P j f =ᵐ[π] Tpow P j g := by
  induction j with
  | zero => simpa [Tpow] using h
  | succ j ih => rw [Tpow_succ', Tpow_succ']; exact kernelApply_congr hinv ih

/-- `∫ h d(P ∘ₘ μ) = ∫ T h dμ` for bounded strongly measurable `h`. -/
lemma integral_comp_kernel {μ : Measure X} [IsFiniteMeasure μ] {h : X → ℂ}
    (hh : StronglyMeasurable h) {C : ℝ} (hC : ∀ y, ‖h y‖ ≤ C) :
    ∫ y, h y ∂(P ∘ₘ μ) = ∫ x, kernelApply P h x ∂μ := by
  rw [← Measure.snd_compProd μ P, Measure.snd, integral_map measurable_snd.aemeasurable
    hh.aestronglyMeasurable]
  have hint : Integrable (fun p : X × X => h p.2) (μ ⊗ₘ P) := by
    refine Integrable.of_bound (hh.comp_measurable measurable_snd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hC p.2)
  rw [Measure.integral_compProd hint]
  rfl

lemma integral_kernelLawAfter {ν : Measure X} [IsFiniteMeasure ν] {h : X → ℂ}
    (hh : StronglyMeasurable h) {C : ℝ} (hC : ∀ y, ‖h y‖ ≤ C) (j : ℕ) :
    ∫ y, h y ∂(kernelLawAfter P ν j) = ∫ x, Tpow P j h x ∂ν := by
  induction j generalizing h with
  | zero => simp [kernelLawAfter, Tpow]
  | succ j ih =>
    have hfin : IsFiniteMeasure (kernelLawAfter P ν j) := by
      clear ih
      induction j with
      | zero => simpa [kernelLawAfter] using inferInstanceAs (IsFiniteMeasure ν)
      | succ j ihj => simp only [kernelLawAfter]; infer_instance
    show ∫ y, h y ∂(P ∘ₘ kernelLawAfter P ν j) = _
    rw [integral_comp_kernel hh hC, Tpow_succ]
    exact ih (stronglyMeasurable_kernelApply hh) (norm_kernelApply_le hC)

lemma integral_Tpow_eq (hinv : Kernel.Invariant P π) {h : X → ℂ}
    (hh : StronglyMeasurable h) {C : ℝ} (hC : ∀ y, ‖h y‖ ≤ C) (j : ℕ) :
    ∫ x, Tpow P j h x ∂π = ∫ x, h x ∂π := by
  induction j generalizing h with
  | zero => simp [Tpow]
  | succ j ih =>
    rw [Tpow_succ, ih (stronglyMeasurable_kernelApply hh) (norm_kernelApply_le hC),
      ← integral_comp_kernel hh hC]
    have : P ∘ₘ π = π := hinv.def
    rw [this]

lemma inner_selfAdjoint_pow (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    {f g : X → ℂ} (hf : MemLp f 2 π) (hg : MemLp g 2 π) (j : ℕ) :
    ∫ x, star (g x) * Tpow P j f x ∂π = ∫ x, star (Tpow P j g x) * f x ∂π := by
  induction j generalizing f g with
  | zero => simp [Tpow]
  | succ j ih =>
    rw [Tpow_succ', inner_selfAdjoint hinv hrev (memLp_Tpow hinv hf j) hg, ih hf
      (memLp_kernelApply hinv hg), ← Tpow_succ, Tpow_succ']


/-! ### D. The warm-start estimate -/

lemma isFiniteMeasure_kernelLawAfter {ν : Measure X} [IsFiniteMeasure ν] (j : ℕ) :
    IsFiniteMeasure (kernelLawAfter P ν j) := by
  induction j with
  | zero => simpa [kernelLawAfter] using inferInstanceAs (IsFiniteMeasure ν)
  | succ j ihj => simp only [kernelLawAfter]; infer_instance

/-- If `|∫_A u| ≤ η` for every measurable `A`, then `∫ |u| ≤ 2η`. -/
lemma integral_abs_le_of_setIntegral {u : X → ℝ} (hu : Integrable u π) {η : ℝ}
    (hum : StronglyMeasurable u) (h : ∀ A, MeasurableSet A → |∫ x in A, u x ∂π| ≤ η) :
    ∫ x, |u x| ∂π ≤ 2 * η := by
  set A := {x | 0 ≤ u x} with hA_def
  have hA : MeasurableSet A := measurableSet_le measurable_const hum.measurable
  have h1 : ∫ x, |u x| ∂π = ∫ x in A, u x ∂π - ∫ x in Aᶜ, u x ∂π := by
    rw [← integral_add_compl hA hu.abs]
    have e1 : ∫ x in A, |u x| ∂π = ∫ x in A, u x ∂π :=
      setIntegral_congr_fun hA fun x hx => abs_of_nonneg hx
    have e2 : ∫ x in Aᶜ, |u x| ∂π = -∫ x in Aᶜ, u x ∂π := by
      rw [← integral_neg]
      exact setIntegral_congr_fun hA.compl fun x hx =>
        abs_of_neg (lt_of_not_ge hx)
    rw [e1, e2]; ring
  rw [h1]
  have h2 := h A hA
  have h3 := h Aᶜ hA.compl
  rw [abs_le] at h2 h3
  linarith [h2.2, h3.1]

lemma warm_bound (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π) {η : ℝ}
    {t : ℕ} (hmix : GeneralMixTimeTwoLe η π P t) {g : X → ℝ} (hgm : StronglyMeasurable g)
    (hg1 : ∀ x, |g x| ≤ 1) (hg0 : ∫ x, g x ∂π = 0) :
    ∃ j ≤ t, (∫ x, star ((g x : ℂ)) * Tpow P j (fun y => (g y : ℂ)) x ∂π).re ≤ 2 * η := by
  set G : X → ℂ := fun y => (g y : ℂ) with hG_def
  have hGm : StronglyMeasurable G := Complex.continuous_ofReal.comp_stronglyMeasurable hgm
  have hG1 : ∀ y, ‖G y‖ ≤ 1 := fun y => by simpa [hG_def] using hg1 y
  have hgi : Integrable g π := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa using hg1 x)
  set ρ : X → NNReal := fun x => (1 + g x).toNNReal with hρ_def
  have hρm : Measurable ρ := (measurable_const.add hgm.measurable).real_toNNReal
  set ν : Measure X := π.withDensity (fun x => (ρ x : ℝ≥0∞)) with hν_def
  have hνuniv : ν Set.univ = 1 := by
    rw [hν_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun x => 1 + g x) π := (integrable_const 1).add hgi
    have h1 : ∫⁻ x, (ρ x : ℝ≥0∞) ∂π = ENNReal.ofReal (∫ x, (1 + g x) ∂π) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x => show (0:ℝ) ≤ 1 + g x by
          linarith [(abs_le.1 (hg1 x)).1])]
      rfl
    rw [h1, integral_add (integrable_const 1) hgi, hg0]; simp
  have hν2 : ν ≤ ENNReal.ofReal 2 • π := by
    rw [Measure.le_iff]
    intro A hA
    rw [hν_def, withDensity_apply _ hA, Measure.smul_apply, smul_eq_mul]
    calc ∫⁻ x in A, (ρ x : ℝ≥0∞) ∂π ≤ ∫⁻ x in A, ENNReal.ofReal 2 ∂π := by
          refine lintegral_mono fun x => ?_
          show ENNReal.ofReal (1 + g x) ≤ ENNReal.ofReal 2
          exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hg1 x)).2])
      _ = ENNReal.ofReal 2 * π A := by rw [setLIntegral_const]
  have hfinν : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact ENNReal.one_lt_top⟩
  obtain ⟨j, hj, hTV⟩ := hmix ν ⟨hνuniv, hν2⟩
  refine ⟨j, hj, ?_⟩
  have hfinj := isFiniteMeasure_kernelLawAfter (P := P) (ν := ν) j
  set νj := kernelLawAfter P ν j with hνj
  -- step 1: `|∫ g · T^j 1_A| ≤ η` for every measurable `A`
  have hstep : ∀ A, MeasurableSet A →
      ‖∫ x, star (G x) * Tpow P j (A.indicator (fun _ => (1 : ℂ))) x ∂π‖ ≤ η := by
    intro A hA
    set I : X → ℂ := A.indicator (fun _ => (1 : ℂ)) with hI_def
    have hIm : StronglyMeasurable I := stronglyMeasurable_const.indicator hA
    have hI1 : ∀ y, ‖I y‖ ≤ 1 := fun y => by
      by_cases hy : y ∈ A <;> simp [hI_def, hy]
    have hbdd : BddAbove (Set.range fun B : {B : Set X // MeasurableSet B} =>
        |(νj B.1).toReal - (π B.1).toReal|) := by
      refine ⟨(νj Set.univ).toReal + 1, ?_⟩
      rintro _ ⟨B, rfl⟩
      have h1 : (νj B.1).toReal ≤ (νj Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      have h2 : (π B.1).toReal ≤ 1 := by
        have := prob_le_one (μ := π) (s := B.1)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
      rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := νj B.1),
        ENNReal.toReal_nonneg (a := π B.1)]
    have hA_bound : |(νj A).toReal - (π A).toReal| ≤ η :=
      le_trans (le_ciSup hbdd ⟨A, hA⟩) hTV
    have e1 : ∫ x, I x ∂νj = ∫ x, Tpow P j I x ∂ν := integral_kernelLawAfter hIm hI1 j
    have e2 : ∫ x, Tpow P j I x ∂ν = ∫ x, ((1 + g x : ℝ) : ℂ) * Tpow P j I x ∂π := by
      rw [hν_def, integral_withDensity_eq_integral_smul hρm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hρ_def]
      rw [NNReal.smul_def, Real.coe_toNNReal _ (by linarith [(abs_le.1 (hg1 x)).1])]
      simp [Complex.real_smul]
    have e3 : ∫ x, Tpow P j I x ∂π = (π A).toReal := by
      rw [integral_Tpow_eq hinv hIm hI1 j, hI_def, integral_indicator_const _ hA]
      simp [Measure.real]
    have hTI : Integrable (Tpow P j I) π := Integrable.of_bound
      (stronglyMeasurable_Tpow hIm j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => norm_Tpow_le hI1 j x)
    have hgTI : Integrable (fun x => G x * Tpow P j I x) π := by
      refine Integrable.of_bound (hGm.mul (stronglyMeasurable_Tpow hIm j)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      calc ‖G x‖ * ‖Tpow P j I x‖ ≤ 1 * 1 :=
            mul_le_mul (hG1 x) (norm_Tpow_le hI1 j x) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have key : ∫ x, star (G x) * Tpow P j I x ∂π = ((νj A).toReal - (π A).toReal : ℝ) := by
      have hνjA : ∫ x, I x ∂νj = ((νj A).toReal : ℂ) := by
        rw [hI_def, integral_indicator_const _ hA]; simp [Measure.real]
      have h4 : ∫ x, ((1 + g x : ℝ) : ℂ) * Tpow P j I x ∂π =
          ∫ x, Tpow P j I x ∂π + ∫ x, G x * Tpow P j I x ∂π := by
        rw [← integral_add hTI hgTI]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hG_def]; push_cast; ring
      have h5 : ∫ x, star (G x) * Tpow P j I x ∂π = ∫ x, G x * Tpow P j I x ∂π := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp [hG_def, Complex.conj_ofReal]
      rw [h5]
      have := e1.trans e2
      rw [hνjA, h4, e3] at this
      push_cast
      linear_combination -this
    rw [key, Complex.norm_real, Real.norm_eq_abs]
    exact hA_bound
  -- step 2: transfer to `∫_A Re(T^j g)` by self-adjointness
  have hGL : MemLp G 2 π := MemLp.of_bound hGm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hG1)
  set u : X → ℝ := fun x => (Tpow P j G x).re with hu_def
  have hTGm : StronglyMeasurable (Tpow P j G) := stronglyMeasurable_Tpow hGm j
  have hum : StronglyMeasurable u := Complex.continuous_re.comp_stronglyMeasurable hTGm
  have hu1 : ∀ x, |u x| ≤ 1 := fun x =>
    (Complex.abs_re_le_norm _).trans (norm_Tpow_le hG1 j x)
  have hui : Integrable u π := Integrable.of_bound hum.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa using hu1 x)
  have hset : ∀ A, MeasurableSet A → |∫ x in A, u x ∂π| ≤ η := by
    intro A hA
    set I : X → ℂ := A.indicator (fun _ => (1 : ℂ)) with hI_def
    have hIm : StronglyMeasurable I := stronglyMeasurable_const.indicator hA
    have hIL : MemLp I 2 π := MemLp.of_bound hIm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ A <;> simp [hI_def, hy])
    have h1 := hstep A hA
    rw [inner_selfAdjoint_pow hinv hrev hIL hGL j] at h1
    have h2 : ∫ x, star (Tpow P j G x) * I x ∂π = ∫ x in A, star (Tpow P j G x) ∂π := by
      rw [← integral_indicator hA]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ A <;> simp [hI_def, hx]
    rw [h2] at h1
    have hTGi : Integrable (Tpow P j G) π := Integrable.of_bound (μ := π)
      hTGm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => norm_Tpow_le hG1 j x)
    have hint : Integrable (fun x => star (Tpow P j G x)) (π.restrict A) :=
      (Integrable.of_bound (μ := π) hTGm.star.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Pi.star_apply, norm_star]; exact norm_Tpow_le hG1 j x)).restrict
    have h3 : ∫ x in A, u x ∂π = (∫ x in A, star (Tpow P j G x) ∂π).re := by
      have h4 := integral_re hint
      simp only [RCLike.re_to_complex] at h4
      rw [← h4]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [hu_def]
    rw [h3]
    exact (Complex.abs_re_le_norm _).trans h1
  have habs := integral_abs_le_of_setIntegral hui hum hset
  -- step 3: conclude
  have hprod : Integrable (fun x => star (G x) * Tpow P j G x) π := by
    refine Integrable.of_bound (hGm.star.mul hTGm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_star]
    calc ‖G x‖ * ‖Tpow P j G x‖ ≤ 1 * 1 :=
          mul_le_mul (hG1 x) (norm_Tpow_le hG1 j x) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h5 := integral_re hprod
  simp only [RCLike.re_to_complex] at h5
  show (∫ x, star (G x) * Tpow P j G x ∂π).re ≤ 2 * η
  rw [← h5]
  calc ∫ x, (star (G x) * Tpow P j G x).re ∂π = ∫ x, g x * u x ∂π := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp [hG_def, hu_def, Complex.mul_re]
    _ ≤ ∫ x, |u x| ∂π := by
        refine integral_mono (hgi.mul_of_top_left ?_) hui.abs fun x => ?_
        · exact (memLp_top_of_bound hum.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun x => by simpa using hu1 x))
        · calc g x * u x ≤ |g x * u x| := le_abs_self _
            _ = |g x| * |u x| := abs_mul _ _
            _ ≤ 1 * |u x| := mul_le_mul_of_nonneg_right (hg1 x) (abs_nonneg _)
            _ = |u x| := one_mul _
    _ ≤ 2 * η := habs


/-! ### E. Spectral domination -/

lemma integrable_inner {f g : X → ℂ} (hf : MemLp f 2 π) (hg : MemLp g 2 π) :
    Integrable (fun x => star (f x) * g x) π := by
  have hf' : MemLp (fun x => star (f x)) 2 π := hf.star
  exact hf'.integrable_mul hg

lemma Tpow_add (hinv : Kernel.Invariant P π) {f g : X → ℂ} (hf : MemLp f 2 π)
    (hg : MemLp g 2 π) (a b : ℂ) (j : ℕ) :
    Tpow P j (fun y => a * f y + b * g y) =ᵐ[π]
      fun x => a * Tpow P j f x + b * Tpow P j g x := by
  induction j with
  | zero => simp [Tpow]
  | succ j ih =>
    rw [Tpow_succ', Tpow_succ', Tpow_succ']
    refine (kernelApply_congr hinv ih).trans ?_
    exact kernelApply_add hinv ((memLp_Tpow hinv hf j).integrable one_le_two)
      ((memLp_Tpow hinv hg j).integrable one_le_two) a b

lemma Tpow_add_mul (i j : ℕ) (f : X → ℂ) : Tpow P (i + j) f = Tpow P i (Tpow P j f) := by
  simp [Tpow, Function.iterate_add_apply]

/-- Positivity of `T^j` on `L²`. -/
lemma Tpow_pos (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hpos : IsPositiveMarkovOperator π P) {f : X → ℂ} (hf : MemLp f 2 π) (j : ℕ) :
    0 ≤ (∫ x, star (f x) * Tpow P j f x ∂π).re := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [show 2 * k = k + k by ring, Tpow_add_mul,
      inner_selfAdjoint_pow hinv hrev (memLp_Tpow hinv hf k) hf k]
    have h : ∀ x, (star (Tpow P k f x) * Tpow P k f x).re = ‖Tpow P k f x‖ ^ 2 := fun x => by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      norm_cast
    have := integral_re (integrable_inner (memLp_Tpow hinv hf k) (memLp_Tpow hinv hf k))
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    exact integral_nonneg fun x => by rw [h x]; positivity
  · rw [show 2 * k + 1 = k + (1 + k) by ring, Tpow_add_mul,
      inner_selfAdjoint_pow hinv hrev (memLp_Tpow hinv hf (1 + k)) hf k]
    rw [show 1 + k = k + 1 by ring, Tpow_succ']
    have hk := memLp_Tpow hinv hf k
    exact hpos _ hk (memLp_kernelApply hinv hk) (integrable_inner hk (memLp_kernelApply hinv hk))

lemma two_mul_le_sq_add {u v c : ℝ} (hc : 0 < c) :
    u * v ≤ c / 2 * u ^ 2 + 1 / (2 * c) * v ^ 2 := by
  have h := sq_nonneg (c * u - v)
  have : c / 2 * u ^ 2 + 1 / (2 * c) * v ^ 2 - u * v = (c * u - v) ^ 2 / (2 * c) := by
    field_simp; ring
  have h2 : 0 ≤ (c * u - v) ^ 2 / (2 * c) := by positivity
  linarith

lemma re_inner_le {f g : X → ℂ} (hf : MemLp f 2 π) (hg : MemLp g 2 π) {c : ℝ} (hc : 0 < c) :
    (∫ x, star (f x) * g x ∂π).re ≤
      c / 2 * ∫ x, ‖f x‖ ^ 2 ∂π + 1 / (2 * c) * ∫ x, ‖g x‖ ^ 2 ∂π := by
  have h1 := integral_re (integrable_inner hf hg)
  simp only [RCLike.re_to_complex] at h1
  rw [← h1, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hf.integrable_norm_pow (by norm_num)).const_mul _)
      ((hg.integrable_norm_pow (by norm_num)).const_mul _)]
  refine integral_mono (integrable_inner hf hg).re
    (((hf.integrable_norm_pow (by norm_num)).const_mul _).add
      ((hg.integrable_norm_pow (by norm_num)).const_mul _)) fun x => ?_
  calc (star (f x) * g x).re ≤ ‖star (f x) * g x‖ := Complex.re_le_norm _
    _ = ‖f x‖ * ‖g x‖ := by rw [norm_mul, norm_star]
    _ ≤ c / 2 * ‖f x‖ ^ 2 + 1 / (2 * c) * ‖g x‖ ^ 2 := two_mul_le_sq_add hc


section Slow

variable {t : ℕ} {S : (X → ℂ) → X → ℂ}

lemma S_Tpow_comm (hinv : Kernel.Invariant P π) (hS : IsSlowProjection π P t S) (f : X → ℂ)
    (j : ℕ) : S (Tpow P j f) =ᵐ[π] Tpow P j (S f) := by
  induction j with
  | zero => simp [Tpow]
  | succ j ih =>
    rw [Tpow_succ', Tpow_succ']
    have h5 : S (kernelApply P (Tpow P j f)) =ᵐ[π] kernelApply P (S (Tpow P j f)) :=
      hS.2.2.2.2.1 (Tpow P j f)
    exact h5.trans (kernelApply_congr hinv ih)

lemma integral_normSq_eq_re {f : X → ℂ} (hf : MemLp f 2 π) :
    (∫ x, star (f x) * f x ∂π).re = ∫ x, ‖f x‖ ^ 2 ∂π := by
  have h1 := integral_re (integrable_inner hf hf)
  simp only [RCLike.re_to_complex] at h1
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  norm_cast

/-- On the slow range, `T^j` dominates `a^j`, `a = 1 - 1/(2t)`. -/
lemma slow_lower (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hS : IsSlowProjection π P t S) (ht : 1 ≤ t) {h : X → ℂ} (hh : MemLp h 2 π)
    (hSh : S h =ᵐ[π] h) (j : ℕ) :
    (1 - 1 / (2 * (t : ℝ))) ^ j * ∫ x, ‖h x‖ ^ 2 ∂π ≤
      (∫ x, star (h x) * Tpow P j h x ∂π).re := by
  set a : ℝ := 1 - 1 / (2 * (t : ℝ)) with ha_def
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ha0 : 0 < a := by
    rw [ha_def]
    have : 1 / (2 * (t : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set N : ℕ → ℝ := fun k => ∫ x, ‖Tpow P k h x‖ ^ 2 ∂π with hN_def
  have hN0 : ∀ k, 0 ≤ N k := fun k => integral_nonneg fun x => by positivity
  have hstep : ∀ k, a * N k ≤ (∫ x, star (Tpow P k h x) * kernelApply P (Tpow P k h) x ∂π).re := by
    intro k
    set hk := Tpow P k h with hhk
    have hkL : MemLp hk 2 π := memLp_Tpow hinv hh k
    have hShk : S hk =ᵐ[π] hk := (S_Tpow_comm hinv hS h k).trans (Tpow_congr hinv hSh k)
    have hSkL : MemLp (S hk) 2 π := hS.2.1 hk hkL
    have hTSkL : MemLp (kernelApply P (S hk)) 2 π := memLp_kernelApply hinv hSkL
    have hax := hS.2.2.2.2.2.2.1 hk (hkL.integrable one_le_two) (hSkL.integrable one_le_two)
      (hTSkL.integrable one_le_two) (integrable_inner hSkL hTSkL)
    have e1 : ∫ x, ‖S hk x‖ ^ 2 ∂π = N k :=
      integral_congr_ae (hShk.mono fun x hx => by show ‖S hk x‖ ^ 2 = ‖hk x‖ ^ 2; rw [hx])
    have e2 : ∫ x, star (S hk x) * kernelApply P (S hk) x ∂π =
        ∫ x, star (hk x) * kernelApply P hk x ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [hShk, kernelApply_congr hinv hShk] with x h1 h2
      rw [h1, h2]
    rw [e1, e2] at hax
    exact hax
  have hgrow : ∀ k, a ^ 2 * N k ≤ N (k + 1) := by
    intro k
    have h1 := hstep k
    have h2 := re_inner_le (memLp_Tpow hinv hh k) (memLp_kernelApply hinv (memLp_Tpow hinv hh k)) ha0
    have e : ∫ x, ‖kernelApply P (Tpow P k h) x‖ ^ 2 ∂π = N (k + 1) := by
      simp only [hN_def, Tpow_succ']
    rw [e] at h2
    have h3 : a * N k ≤ a / 2 * N k + 1 / (2 * a) * N (k + 1) := h1.trans h2
    have h4 : a / 2 * N k ≤ 1 / (2 * a) * N (k + 1) := by linarith
    have h5 : a ^ 2 * N k = 2 * a * (a / 2 * N k) := by ring
    have h6 : N (k + 1) = 2 * a * (1 / (2 * a) * N (k + 1)) := by field_simp
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hpowN : ∀ k, a ^ (2 * k) * N 0 ≤ N k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (2 * (k + 1)) * N 0 = a ^ 2 * (a ^ (2 * k) * N 0) := by ring
        _ ≤ a ^ 2 * N k := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ N (k + 1) := hgrow k
  have hN0eq : N 0 = ∫ x, ‖h x‖ ^ 2 ∂π := by simp [hN_def, Tpow]
  rw [← hN0eq]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · have hT : Tpow P (2 * k) h = Tpow P k (Tpow P k h) := by
      rw [show 2 * k = k + k by ring, Tpow_add_mul]
    rw [hT, inner_selfAdjoint_pow hinv hrev (memLp_Tpow hinv hh k) hh k,
      integral_normSq_eq_re (memLp_Tpow hinv hh k)]
    exact hpowN k
  · have hT : Tpow P (2 * k + 1) h = Tpow P k (kernelApply P (Tpow P k h)) := by
      rw [show 2 * k + 1 = k + (k + 1) by ring, Tpow_add_mul, Tpow_succ']
    rw [hT, inner_selfAdjoint_pow hinv hrev
      (memLp_kernelApply hinv (memLp_Tpow hinv hh k)) hh k]
    calc a ^ (2 * k + 1) * N 0 = a * (a ^ (2 * k) * N 0) := by ring
      _ ≤ a * N k := mul_le_mul_of_nonneg_left (hpowN k) ha0.le
      _ ≤ _ := hstep k


lemma inner_conj_swap {f g : X → ℂ} :
    ∫ x, star (f x) * g x ∂π = star (∫ x, star (g x) * f x ∂π) := by
  have h := integral_conj (μ := π) (f := fun x => star (g x) * f x)
  show _ = (starRingEnd ℂ) _
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.star_def, Complex.conj_conj]
  ring

/-- The cross terms vanish: `Re⟨g, T^j g⟩ = Re⟨Sg, T^j Sg⟩ + Re⟨g - Sg, T^j (g - Sg)⟩`. -/
lemma decomposition (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hS : IsSlowProjection π P t S) {g : X → ℂ} (hg : MemLp g 2 π) (j : ℕ) :
    (∫ x, star (g x) * Tpow P j g x ∂π).re =
      (∫ x, star (S g x) * Tpow P j (S g) x ∂π).re +
        (∫ x, star (g x - S g x) * Tpow P j (fun y => g y - S g y) x ∂π).re := by
  set u := S g with hu
  set h : X → ℂ := fun y => g y - u y with hh_def
  have huL : MemLp u 2 π := hS.2.1 g hg
  have hhL : MemLp h 2 π := hg.sub huL
  -- `T^j g = T^j u + T^j h`
  have hsplit : Tpow P j g =ᵐ[π] fun x => Tpow P j u x + Tpow P j h x := by
    have h1 := Tpow_add hinv huL hhL 1 1 j
    have e : (fun y => (1 : ℂ) * u y + 1 * h y) = g := by
      funext y; simp only [hh_def]; ring
    rw [e] at h1
    exact h1.trans (Filter.Eventually.of_forall fun x => by simp)
  -- `T^j h = T^j g - T^j u`
  have hsplit2 : Tpow P j h =ᵐ[π] fun x => Tpow P j g x - Tpow P j u x := by
    have h1 := Tpow_add hinv hg huL 1 (-1) j
    have e : (fun y => (1 : ℂ) * g y + -1 * u y) = h := by
      funext y; simp only [hh_def]; ring
    rw [e] at h1
    exact h1.trans (Filter.Eventually.of_forall fun x => by simp; ring)
  have hTuL := memLp_Tpow hinv huL j
  have hThL := memLp_Tpow hinv hhL j
  have hTgL := memLp_Tpow hinv hg j
  -- `⟨u, T^j g⟩ = ⟨u, T^j u⟩`
  have hcross0 : ∫ x, star (u x) * Tpow P j g x ∂π = ∫ x, star (u x) * Tpow P j u x ∂π := by
    have hc := S_Tpow_comm hinv hS g j
    have hSu : S u =ᵐ[π] u := hS.2.2.1 g
    have hSTgL : MemLp (S (Tpow P j g)) 2 π := hS.2.1 _ hTgL
    have hSuL : MemLp (S u) 2 π := hS.2.1 _ huL
    have hsa := hS.2.2.2.1 u (Tpow P j g) (huL.integrable one_le_two)
      (hTgL.integrable one_le_two) (hSuL.integrable one_le_two) (hSTgL.integrable one_le_two)
    calc ∫ x, star (u x) * Tpow P j g x ∂π = ∫ x, star (S u x) * Tpow P j g x ∂π := by
          refine integral_congr_ae (hSu.mono fun x hx => ?_)
          simp only [hx]
      _ = ∫ x, star (u x) * S (Tpow P j g) x ∂π := hsa
      _ = ∫ x, star (u x) * Tpow P j u x ∂π := by
          refine integral_congr_ae (hc.mono fun x hx => ?_)
          simp only [hx, hu]
  have hcross1 : ∫ x, star (u x) * Tpow P j h x ∂π = 0 := by
    calc ∫ x, star (u x) * Tpow P j h x ∂π
        = ∫ x, (star (u x) * Tpow P j g x - star (u x) * Tpow P j u x) ∂π := by
          refine integral_congr_ae (hsplit2.mono fun x hx => ?_)
          simp only [hx]; ring
      _ = 0 := by
          rw [integral_sub (integrable_inner huL hTgL) (integrable_inner huL hTuL), hcross0,
            sub_self]
  have hcross2 : ∫ x, star (h x) * Tpow P j u x ∂π = 0 := by
    rw [inner_selfAdjoint_pow hinv hrev huL hhL j, inner_conj_swap, hcross1, star_zero]
  -- expand
  have hexp : ∫ x, star (g x) * Tpow P j g x ∂π =
      ∫ x, star (u x) * Tpow P j u x ∂π + ∫ x, star (u x) * Tpow P j h x ∂π +
        (∫ x, star (h x) * Tpow P j u x ∂π + ∫ x, star (h x) * Tpow P j h x ∂π) := by
    have i1 : Integrable (fun x => star (u x) * Tpow P j u x + star (u x) * Tpow P j h x) π :=
      (integrable_inner huL hTuL).add (integrable_inner huL hThL)
    have i2 : Integrable (fun x => star (h x) * Tpow P j u x + star (h x) * Tpow P j h x) π :=
      (integrable_inner hhL hTuL).add (integrable_inner hhL hThL)
    rw [← integral_add (integrable_inner huL hTuL) (integrable_inner huL hThL),
      ← integral_add (integrable_inner hhL hTuL) (integrable_inner hhL hThL),
      ← integral_add i1 i2]
    refine integral_congr_ae (hsplit.mono fun x hx => ?_)
    simp only [hx, hh_def, star_sub]
    ring
  rw [hexp, hcross1, hcross2]
  simp only [add_zero, zero_add, Complex.add_re]
  rfl

/-- Spectral domination: `½ ‖S g‖² ≤ Re⟨g, T^j g⟩` for `j ≤ t`. -/
lemma spectral_domination (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hpos : IsPositiveMarkovOperator π P) (hS : IsSlowProjection π P t S) (ht : 1 ≤ t)
    {g : X → ℂ} (hg : MemLp g 2 π) {j : ℕ} (hj : j ≤ t) :
    1 / 2 * ∫ x, ‖S g x‖ ^ 2 ∂π ≤ (∫ x, star (g x) * Tpow P j g x ∂π).re := by
  have huL : MemLp (S g) 2 π := hS.2.1 g hg
  rw [decomposition hinv hrev hS hg j]
  have h1 := slow_lower hinv hrev hS ht huL (hS.2.2.1 g) j
  have hdL : MemLp (fun y => g y - S g y) 2 π := hg.sub huL
  have h2 : 0 ≤ (∫ x, star (g x - S g x) * Tpow P j (fun y => g y - S g y) x ∂π).re :=
    Tpow_pos hinv hrev hpos hdL j
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set a : ℝ := 1 - 1 / (2 * (t : ℝ)) with ha_def
  have ha1 : a ≤ 1 := by
    rw [ha_def]
    have : 0 ≤ 1 / (2 * (t : ℝ)) := by positivity
    linarith
  have ha0 : 0 ≤ a := by
    rw [ha_def]
    have : 1 / (2 * (t : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hbern : 1 / 2 ≤ a ^ t := by
    have := one_add_mul_le_pow (a := -(1 / (2 * (t : ℝ)))) (by
      have : 1 / (2 * (t : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith) t
    have e : (1 : ℝ) + (t : ℝ) * -(1 / (2 * (t : ℝ))) = 1 / 2 := by field_simp; ring
    rw [e] at this
    rw [ha_def]; simpa [sub_eq_add_neg] using this
  have haj : 1 / 2 ≤ a ^ j :=
    hbern.trans (pow_le_pow_of_le_one ha0 ha1 hj)
  have hnn : 0 ≤ ∫ x, ‖S g x‖ ^ 2 ∂π := integral_nonneg fun x => by positivity
  have h3 : 1 / 2 * ∫ x, ‖S g x‖ ^ 2 ∂π ≤ a ^ j * ∫ x, ‖S g x‖ ^ 2 ∂π :=
    mul_le_mul_of_nonneg_right haj hnn
  linarith


/-! ### F. Scalar estimates -/

lemma S_lin (hS : IsSlowProjection π P t S) (a b : ℂ) (f g : X → ℂ) :
    S (fun y => a * f y + b * g y) =ᵐ[π] fun x => a * S f x + b * S g x := hS.1 a b f g

lemma S_add (hS : IsSlowProjection π P t S) (f g : X → ℂ) :
    S (fun y => f y + g y) =ᵐ[π] fun x => S f x + S g x := by
  have h := S_lin hS 1 1 f g
  simp only [one_mul] at h
  exact h

lemma S_sub (hS : IsSlowProjection π P t S) (f g : X → ℂ) :
    S (fun y => f y - g y) =ᵐ[π] fun x => S f x - S g x := by
  have h := S_lin hS 1 (-1) f g
  have e : (fun y => (1 : ℂ) * f y + -1 * g y) = fun y => f y - g y := by funext y; ring
  rw [e] at h
  exact h.trans (Filter.Eventually.of_forall fun x => by simp only; ring)

lemma S_smul (hS : IsSlowProjection π P t S) (a : ℂ) (f : X → ℂ) :
    S (fun y => a * f y) =ᵐ[π] fun x => a * S f x := by
  have h := S_lin hS a 0 f f
  have e : (fun y => a * f y + 0 * f y) = fun y => a * f y := by funext y; ring
  rw [e] at h
  exact h.trans (Filter.Eventually.of_forall fun x => by simp only; ring)

/-- `S` is an `L²` contraction. -/
lemma S_contraction (hS : IsSlowProjection π P t S) {f : X → ℂ} (hf : MemLp f 2 π) :
    ∫ x, ‖S f x‖ ^ 2 ∂π ≤ ∫ x, ‖f x‖ ^ 2 ∂π := by
  have hSf : MemLp (S f) 2 π := hS.2.1 f hf
  have hSSf : MemLp (S (S f)) 2 π := hS.2.1 _ hSf
  have hsa := hS.2.2.2.1 f (S f) (hf.integrable one_le_two) (hSf.integrable one_le_two)
    (hSf.integrable one_le_two) (hSSf.integrable one_le_two)
  have e1 : ∫ x, star (f x) * S (S f) x ∂π = ∫ x, star (f x) * S f x ∂π :=
    integral_congr_ae ((hS.2.2.1 f).mono fun x hx => by simp only [hx])
  rw [e1] at hsa
  have h1 := integral_normSq_eq_re hSf
  rw [hsa] at h1
  have h2 := re_inner_le hf hSf (c := 1) one_pos
  rw [h1] at h2
  linarith

lemma S_ae_zero (hS : IsSlowProjection π P t S) {f : X → ℂ} (hf : f =ᵐ[π] 0) :
    S f =ᵐ[π] 0 := by
  have hfL : MemLp f 2 π := (MemLp.zero (μ := π) (p := 2)).ae_eq hf.symm
  have h1 := S_contraction hS hfL
  have h2 : ∫ x, ‖f x‖ ^ 2 ∂π = 0 :=
    integral_eq_zero_of_ae (hf.mono fun x hx => by simp [hx])
  rw [h2] at h1
  have hSfL : MemLp (S f) 2 π := hS.2.1 f hfL
  have h3 : ∫ x, ‖S f x‖ ^ 2 ∂π = 0 := le_antisymm h1 (integral_nonneg fun x => by positivity)
  rw [integral_eq_zero_iff_of_nonneg (fun x => by positivity)
    (hSfL.integrable_norm_pow (by norm_num))] at h3
  exact h3.mono fun x hx => by simpa using hx

lemma S_congr (hS : IsSlowProjection π P t S) {f g : X → ℂ} (h : f =ᵐ[π] g) :
    S f =ᵐ[π] S g := by
  have h1 : S (fun y => f y - g y) =ᵐ[π] 0 :=
    S_ae_zero hS (h.mono fun x hx => by simp [hx])
  have h2 := S_sub hS f g
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1] at hx2
  have := hx2.symm
  simp only [Pi.zero_apply] at this
  exact sub_eq_zero.1 this


section Mix

variable {η : ℝ}

lemma Linf_real (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hpos : IsPositiveMarkovOperator π P) (hS : IsSlowProjection π P t S) (ht : 1 ≤ t)
    (hmix : GeneralMixTimeTwoLe η π P t) {g : X → ℝ} (hgm : StronglyMeasurable g)
    (hg1 : ∀ x, |g x| ≤ 1) (hg0 : ∫ x, g x ∂π = 0) :
    ∫ x, ‖S (fun y => (g y : ℂ)) x‖ ^ 2 ∂π ≤ 4 * η := by
  obtain ⟨j, hj, hw⟩ := warm_bound hinv hrev hmix hgm hg1 hg0
  have hGL : MemLp (fun y => (g y : ℂ)) 2 π :=
    MemLp.of_bound (Complex.continuous_ofReal.comp_stronglyMeasurable hgm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa using hg1 x)
  have hd := spectral_domination hinv hrev hpos hS ht hGL hj
  linarith

lemma Linf_real_scaled (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hpos : IsPositiveMarkovOperator π P) (hS : IsSlowProjection π P t S) (ht : 1 ≤ t)
    (hmix : GeneralMixTimeTwoLe η π P t) {g : X → ℝ} (hgm : StronglyMeasurable g) {M : ℝ}
    (hM : 0 < M) (hgM : ∀ x, |g x| ≤ M) (hg0 : ∫ x, g x ∂π = 0) :
    ∫ x, ‖S (fun y => (g y : ℂ)) x‖ ^ 2 ∂π ≤ 4 * η * M ^ 2 := by
  set g' : X → ℝ := fun x => g x / M with hg'_def
  have hg'm : StronglyMeasurable g' := (hgm.measurable.div_const M).stronglyMeasurable
  have hg'1 : ∀ x, |g' x| ≤ 1 := fun x => by
    rw [hg'_def, abs_div, abs_of_pos hM, div_le_one hM]; exact hgM x
  have hg'0 : ∫ x, g' x ∂π = 0 := by rw [hg'_def, integral_div, hg0, zero_div]
  have h1 := Linf_real hinv hrev hpos hS ht hmix hg'm hg'1 hg'0
  have e : (fun y => (g' y : ℂ)) = fun y => ((1 / M : ℝ) : ℂ) * (g y : ℂ) := by
    funext y; simp [hg'_def]; ring
  rw [e] at h1
  have h2 := S_smul hS ((1 / M : ℝ) : ℂ) (fun y => (g y : ℂ))
  have e2 : ∫ x, ‖S (fun y => ((1 / M : ℝ) : ℂ) * (g y : ℂ)) x‖ ^ 2 ∂π =
      (1 / M) ^ 2 * ∫ x, ‖S (fun y => (g y : ℂ)) x‖ ^ 2 ∂π := by
    rw [← integral_const_mul]
    refine integral_congr_ae (h2.mono fun x hx => ?_)
    simp only [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one,
      abs_of_pos hM, mul_pow]
  rw [e2] at h1
  have hM2 : 0 < (1 / M) ^ 2 := by positivity
  have h3 : ∫ x, ‖S (fun y => (g y : ℂ)) x‖ ^ 2 ∂π ≤ 4 * η / (1 / M) ^ 2 := by
    rw [le_div_iff₀ hM2]; linarith
  calc _ ≤ 4 * η / (1 / M) ^ 2 := h3
    _ = 4 * η * M ^ 2 := by field_simp

lemma sq_norm_add_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

lemma Linf_complex (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hpos : IsPositiveMarkovOperator π P) (hS : IsSlowProjection π P t S) (ht : 1 ≤ t)
    (hmix : GeneralMixTimeTwoLe η π P t) {f : X → ℂ} (hfm : StronglyMeasurable f) {M : ℝ}
    (hM : 0 < M) (hfM : ∀ x, ‖f x‖ ≤ M) :
    ∫ x, ‖S f x‖ ^ 2 ∂π ≤ 64 * η * M ^ 2 := by
  have hfi : Integrable f π := Integrable.of_bound hfm.aestronglyMeasurable M
    (Filter.Eventually.of_forall hfM)
  set c : ℂ := ∫ x, f x ∂π with hc_def
  have hcM : ‖c‖ ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := π) (Filter.Eventually.of_forall hfM)
    simpa using this
  set u : X → ℝ := fun x => (f x - c).re with hu_def
  set v : X → ℝ := fun x => (f x - c).im with hv_def
  have hum : StronglyMeasurable u :=
    Complex.continuous_re.comp_stronglyMeasurable (hfm.sub stronglyMeasurable_const)
  have hvm : StronglyMeasurable v :=
    Complex.continuous_im.comp_stronglyMeasurable (hfm.sub stronglyMeasurable_const)
  have hfc : ∀ x, ‖f x - c‖ ≤ 2 * M := fun x =>
    (norm_sub_le _ _).trans (by linarith [hfM x])
  have hu2 : ∀ x, |u x| ≤ 2 * M := fun x => (Complex.abs_re_le_norm _).trans (hfc x)
  have hv2 : ∀ x, |v x| ≤ 2 * M := fun x => (Complex.abs_im_le_norm _).trans (hfc x)
  have hint : Integrable (fun x => f x - c) π := hfi.sub (integrable_const c)
  have hzero : ∫ x, (f x - c) ∂π = 0 := by
    rw [integral_sub hfi (integrable_const c)]; simp [hc_def]
  have hu0 : ∫ x, u x ∂π = 0 := by
    have h := integral_re hint
    simp only [RCLike.re_to_complex] at h
    rw [hu_def, h, hzero, Complex.zero_re]
  have hv0 : ∫ x, v x ∂π = 0 := by
    have h := integral_im hint
    simp only [RCLike.im_to_complex] at h
    rw [hv_def, h, hzero, Complex.zero_im]
  have hU := Linf_real_scaled hinv hrev hpos hS ht hmix hum (by linarith) hu2 hu0
  have hV := Linf_real_scaled hinv hrev hpos hS ht hmix hvm (by linarith) hv2 hv0
  set U : X → ℂ := fun y => (u y : ℂ) with hU_def
  set V : X → ℂ := fun y => (v y : ℂ) with hV_def
  -- `S f = S U + i S V`
  have hW : S (fun y => 1 * U y + Complex.I * V y) =ᵐ[π]
      fun x => 1 * S U x + Complex.I * S V x := S_lin hS 1 Complex.I U V
  have hfeq : f = fun y => 1 * (fun y => 1 * U y + Complex.I * V y) y + c * (fun _ => (1 : ℂ)) y := by
    funext y
    simp only [hU_def, hV_def, hu_def, hv_def, one_mul, mul_one]
    have := Complex.re_add_im (f y - c)
    rw [mul_comm] at this
    linear_combination -this
  have hSf : S f =ᵐ[π] fun x => S U x + Complex.I * S V x := by
    have h1 := S_lin hS 1 c (fun y => 1 * U y + Complex.I * V y) (fun _ => (1 : ℂ))
    rw [← hfeq] at h1
    have h2 : S (fun _ => (1 : ℂ)) =ᵐ[π] 0 := hS.2.2.2.2.2.1 1
    filter_upwards [h1, h2, hW] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]; simp
  have hUL : MemLp (S U) 2 π := hS.2.1 U (MemLp.of_bound
    (Complex.continuous_ofReal.comp_stronglyMeasurable hum).aestronglyMeasurable (2 * M)
    (Filter.Eventually.of_forall fun x => by
      simp only [hU_def, Complex.norm_real, Real.norm_eq_abs]; exact hu2 x))
  have hVL : MemLp (S V) 2 π := hS.2.1 V (MemLp.of_bound
    (Complex.continuous_ofReal.comp_stronglyMeasurable hvm).aestronglyMeasurable (2 * M)
    (Filter.Eventually.of_forall fun x => by
      simp only [hV_def, Complex.norm_real, Real.norm_eq_abs]; exact hv2 x))
  calc ∫ x, ‖S f x‖ ^ 2 ∂π = ∫ x, ‖S U x + Complex.I * S V x‖ ^ 2 ∂π :=
        integral_congr_ae (hSf.mono fun x hx => by simp only [hx])
    _ ≤ ∫ x, (2 * ‖S U x‖ ^ 2 + 2 * ‖S V x‖ ^ 2) ∂π := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          (((hUL.integrable_norm_pow (by norm_num)).const_mul 2).add
            ((hVL.integrable_norm_pow (by norm_num)).const_mul 2))
          (Filter.Eventually.of_forall fun x => ?_)
        have := sq_norm_add_le (S U x) (Complex.I * S V x)
        simpa [norm_mul] using this
    _ = 2 * ∫ x, ‖S U x‖ ^ 2 ∂π + 2 * ∫ x, ‖S V x‖ ^ 2 ∂π := by
        rw [integral_add ((hUL.integrable_norm_pow (by norm_num)).const_mul 2)
          ((hVL.integrable_norm_pow (by norm_num)).const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (4 * η * (2 * M) ^ 2) + 2 * (4 * η * (2 * M) ^ 2) := by linarith
    _ = 64 * η * M ^ 2 := by ring


/-- The scalar `L⁴ → L²` estimate: `‖S f‖₂² ≤ 32 √η ‖f‖₄²`. -/
lemma L4_scalar (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hpos : IsPositiveMarkovOperator π P) (hS : IsSlowProjection π P t S) (ht : 1 ≤ t)
    (hmix : GeneralMixTimeTwoLe η π P t) (hη : 0 < η) {f : X → ℂ} (hf : MemLp f 4 π) :
    ∫ x, ‖S f x‖ ^ 2 ∂π ≤ 32 * Real.sqrt η * Real.sqrt (∫ x, ‖f x‖ ^ 4 ∂π) := by
  set f' := hf.1.mk f with hf'_def
  have hf'm : StronglyMeasurable f' := hf.1.stronglyMeasurable_mk
  have hff' : f =ᵐ[π] f' := hf.1.ae_eq_mk
  have hf'4 : MemLp f' 4 π := hf.ae_eq hff'
  have hf'2 : MemLp f' 2 π := hf'4.mono_exponent (by norm_num)
  have e1 : ∫ x, ‖S f x‖ ^ 2 ∂π = ∫ x, ‖S f' x‖ ^ 2 ∂π :=
    integral_congr_ae ((S_congr hS hff').mono fun x hx => by simp only [hx])
  have e2 : ∫ x, ‖f x‖ ^ 4 ∂π = ∫ x, ‖f' x‖ ^ 4 ∂π :=
    integral_congr_ae (hff'.mono fun x hx => by simp only [hx])
  rw [e1, e2]
  set Q := ∫ x, ‖f' x‖ ^ 4 ∂π with hQ_def
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => by positivity
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  rcases hQ0.eq_or_lt with hQ | hQ
  · -- `f' = 0` almost everywhere
    have h0 : f' =ᵐ[π] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun x => by positivity)
        (hf'4.integrable_norm_pow (by norm_num))).1 hQ.symm
      exact this.mono fun x hx => by simpa using hx
    have hS0 := S_ae_zero hS h0
    have : ∫ x, ‖S f' x‖ ^ 2 ∂π = 0 :=
      integral_eq_zero_of_ae (hS0.mono fun x hx => by simp [hx])
    rw [this, ← hQ]; simp
  · set B := Real.sqrt (Real.sqrt Q / (8 * Real.sqrt η)) with hB_def
    have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
    have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
    have hB2 : B ^ 2 = Real.sqrt Q / (8 * Real.sqrt η) := Real.sq_sqrt (by positivity)
    set A : Set X := {x | ‖f' x‖ ≤ B} with hA_def
    have hA : MeasurableSet A := measurableSet_le hf'm.norm.measurable measurable_const
    set f1 : X → ℂ := A.indicator f' with hf1_def
    set f2 : X → ℂ := fun x => f' x - f1 x with hf2_def
    have hf1m : StronglyMeasurable f1 := hf'm.indicator hA
    have hf1B : ∀ x, ‖f1 x‖ ≤ B := fun x => by
      by_cases hx : x ∈ A
      · rw [hf1_def, Set.indicator_of_mem hx]; exact hx
      · rw [hf1_def, Set.indicator_of_notMem hx, norm_zero]; exact hB.le
    have hf1L : MemLp f1 2 π := MemLp.of_bound hf1m.aestronglyMeasurable B
      (Filter.Eventually.of_forall hf1B)
    have hf2L : MemLp f2 2 π := hf'2.sub hf1L
    have hsplit : S f' =ᵐ[π] fun x => S f1 x + S f2 x := by
      have e : f' = fun y => f1 y + f2 y := by funext y; simp [hf2_def]
      have h := S_add hS f1 f2
      rw [← e] at h
      exact h
    have h1 := Linf_complex hinv hrev hpos hS ht hmix hf1m hB hf1B
    have h2 := S_contraction hS hf2L
    have h3 : ∫ x, ‖f2 x‖ ^ 2 ∂π ≤ Q / B ^ 2 := by
      rw [hQ_def, ← integral_div]
      refine integral_mono (hf2L.integrable_norm_pow (by norm_num))
        ((hf'4.integrable_norm_pow (by norm_num)).div_const _) fun x => ?_
      by_cases hx : x ∈ A
      · have : f2 x = 0 := by simp [hf2_def, hf1_def, Set.indicator_of_mem hx]
        rw [this, norm_zero, zero_pow two_ne_zero]; positivity
      · have hfx : f2 x = f' x := by simp [hf2_def, hf1_def, Set.indicator_of_notMem hx]
        rw [hfx]
        have hlt : B < ‖f' x‖ := lt_of_not_ge hx
        rw [le_div_iff₀ (by positivity)]
        have : B ^ 2 ≤ ‖f' x‖ ^ 2 := pow_le_pow_left₀ hB.le hlt.le 2
        nlinarith [sq_nonneg ‖f' x‖]
    have hSf1L : MemLp (S f1) 2 π := hS.2.1 f1 hf1L
    have hSf2L : MemLp (S f2) 2 π := hS.2.1 f2 hf2L
    calc ∫ x, ‖S f' x‖ ^ 2 ∂π = ∫ x, ‖S f1 x + S f2 x‖ ^ 2 ∂π :=
          integral_congr_ae (hsplit.mono fun x hx => by simp only [hx])
      _ ≤ ∫ x, (2 * ‖S f1 x‖ ^ 2 + 2 * ‖S f2 x‖ ^ 2) ∂π := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
            (((hSf1L.integrable_norm_pow (by norm_num)).const_mul 2).add
              ((hSf2L.integrable_norm_pow (by norm_num)).const_mul 2))
            (Filter.Eventually.of_forall fun x => sq_norm_add_le _ _)
      _ = 2 * ∫ x, ‖S f1 x‖ ^ 2 ∂π + 2 * ∫ x, ‖S f2 x‖ ^ 2 ∂π := by
          rw [integral_add ((hSf1L.integrable_norm_pow (by norm_num)).const_mul 2)
            ((hSf2L.integrable_norm_pow (by norm_num)).const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * (64 * η * B ^ 2) + 2 * (Q / B ^ 2) := by linarith
      _ = 32 * Real.sqrt η * Real.sqrt Q := by
          rw [hB2]
          obtain ⟨sη, hsη_def⟩ : ∃ s, s = Real.sqrt η := ⟨_, rfl⟩
          obtain ⟨sQ, hsQ_def⟩ : ∃ s, s = Real.sqrt Q := ⟨_, rfl⟩
          rw [← hsη_def, ← hsQ_def]
          have hη2 : η = sη ^ 2 := by rw [hsη_def, Real.sq_sqrt hη.le]
          have hQ2 : Q = sQ ^ 2 := by rw [hsQ_def, Real.sq_sqrt hQ.le]
          have hsη0 : 0 < sη := by rw [hsη_def]; exact hsη
          have hsQ0 : 0 < sQ := by rw [hsQ_def]; exact hsQ
          rw [hη2, hQ2]
          field_simp
          ring


end Mix

end Slow

/-! ### G. Rademacher averages -/

/-- The sign `±1` of a Boolean. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

lemma norm_sgn (b : Bool) : ‖sgn b‖ = 1 := by cases b <;> simp [sgn]

lemma sum_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ ε : Fin (n + 1) → Bool, F ε =
      ∑ ε : Fin n → Bool, (F (Fin.cons true ε) + F (Fin.cons false ε)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  rfl

lemma inner_cons {n : ℕ} (z : Fin (n + 1) → ℂ) (b : Bool) (ε : Fin n → Bool) :
    ∑ k, sgn ((Fin.cons b ε : Fin (n + 1) → Bool) k) * z k =
      sgn b * z 0 + ∑ k : Fin n, sgn (ε k) * z k.succ := by
  rw [Fin.sum_univ_succ]
  simp

lemma card_bool_fun (n : ℕ) : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by
  simp [Finset.card_univ, Fintype.card_bool]

lemma parallelogram (a w : ℂ) : ‖a + w‖ ^ 2 + ‖-a + w‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ w a
  have e1 : ‖-a + w‖ = ‖w - a‖ := by rw [neg_add_eq_sub]
  rw [e1, add_comm a w]
  nlinarith [h]

/-- `Σ_ε |Σ_k ε_k z_k|² = 2ⁿ Σ_k |z_k|²`. -/
lemma rad_sq (n : ℕ) (z : Fin n → ℂ) :
    ∑ ε : Fin n → Bool, ‖∑ k, sgn (ε k) * z k‖ ^ 2 = 2 ^ n * ∑ k, ‖z k‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_cons]
    simp only [inner_cons]
    have h : ∀ ε : Fin n → Bool,
        ‖sgn true * z 0 + ∑ k : Fin n, sgn (ε k) * z k.succ‖ ^ 2 +
          ‖sgn false * z 0 + ∑ k : Fin n, sgn (ε k) * z k.succ‖ ^ 2 =
        2 * ‖z 0‖ ^ 2 + 2 * ‖∑ k : Fin n, sgn (ε k) * z k.succ‖ ^ 2 := by
      intro ε
      simp only [sgn, if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul]
      exact parallelogram _ _
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    rw [ih (fun k => z k.succ), Finset.sum_const, nsmul_eq_mul, card_bool_fun, Fin.sum_univ_succ]
    ring

lemma four_bound (a w : ℂ) :
    ‖a + w‖ ^ 4 + ‖-a + w‖ ^ 4 ≤ 2 * ‖w‖ ^ 4 + 12 * ‖a‖ ^ 2 * ‖w‖ ^ 2 + 2 * ‖a‖ ^ 4 := by
  have hpar := parallelogram a w
  have h1 : ‖a + w‖ ≤ ‖a‖ + ‖w‖ := norm_add_le a w
  have h2 : |‖a‖ - ‖w‖| ≤ ‖a + w‖ := by
    have := abs_norm_sub_norm_le a (-w)
    simpa [sub_neg_eq_add] using this
  set p := ‖a‖ ^ 2 + ‖w‖ ^ 2
  set q := ‖a + w‖ ^ 2 - p
  have hq1 : q ≤ 2 * ‖a‖ * ‖w‖ := by
    have : ‖a + w‖ ^ 2 ≤ (‖a‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  have hq2 : -(2 * ‖a‖ * ‖w‖) ≤ q := by
    have : (‖a‖ - ‖w‖) ^ 2 ≤ ‖a + w‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith
  have hq : q ^ 2 ≤ 4 * ‖a‖ ^ 2 * ‖w‖ ^ 2 := by
    have : q ^ 2 ≤ (2 * ‖a‖ * ‖w‖) ^ 2 := sq_le_sq' hq2 hq1
    nlinarith
  have e1 : ‖a + w‖ ^ 2 = p + q := by ring
  have e2 : ‖-a + w‖ ^ 2 = p - q := by linarith
  have e3 : ‖a + w‖ ^ 4 = (p + q) ^ 2 := by rw [← e1]; ring
  have e4 : ‖-a + w‖ ^ 4 = (p - q) ^ 2 := by rw [← e2]; ring
  rw [e3, e4]
  nlinarith

/-- Khintchine-type bound `Σ_ε |Σ_k ε_k z_k|⁴ ≤ 3·2ⁿ (Σ_k |z_k|²)²`. -/
lemma rad_four (n : ℕ) (z : Fin n → ℂ) :
    ∑ ε : Fin n → Bool, ‖∑ k, sgn (ε k) * z k‖ ^ 4 ≤ 3 * 2 ^ n * (∑ k, ‖z k‖ ^ 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_cons]
    simp only [inner_cons]
    have h : ∀ ε : Fin n → Bool,
        ‖sgn true * z 0 + ∑ k : Fin n, sgn (ε k) * z k.succ‖ ^ 4 +
          ‖sgn false * z 0 + ∑ k : Fin n, sgn (ε k) * z k.succ‖ ^ 4 ≤
        2 * ‖∑ k : Fin n, sgn (ε k) * z k.succ‖ ^ 4 +
          12 * ‖z 0‖ ^ 2 * ‖∑ k : Fin n, sgn (ε k) * z k.succ‖ ^ 2 + 2 * ‖z 0‖ ^ 4 := by
      intro ε
      simp only [sgn, if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul]
      exact four_bound _ _
    refine (Finset.sum_le_sum fun ε _ => h ε).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    rw [rad_sq n (fun k => z k.succ), Finset.sum_const, nsmul_eq_mul, card_bool_fun,
      Fin.sum_univ_succ]
    have ih' := ih (fun k => z k.succ)
    set S' := ∑ k : Fin n, ‖z k.succ‖ ^ 2
    have hS' : 0 ≤ S' := Finset.sum_nonneg fun k _ => by positivity
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have ha : 0 ≤ 2 ^ n * ‖z 0‖ ^ 4 := by positivity
    rw [pow_succ (2 : ℝ) n]
    nlinarith [ih', ha]


section Vec

variable {t : ℕ} {S : (X → ℂ) → X → ℂ} {η : ℝ}

lemma S_finsum (hS : IsSlowProjection π P t S) {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → X → ℂ) :
    S (fun y => ∑ k ∈ s, c k * f k y) =ᵐ[π] fun x => ∑ k ∈ s, c k * S (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hS.2.2.2.2.2.1 0
  | insert a s ha ih =>
    have e : (fun y => ∑ k ∈ insert a s, c k * f k y) =
        fun y => c a * f a y + 1 * (fun y => ∑ k ∈ s, c k * f k y) y := by
      funext y; rw [Finset.sum_insert ha]; ring
    rw [e]
    have h5 : S (fun y => c a * f a y + 1 * (fun y => ∑ k ∈ s, c k * f k y) y) =ᵐ[π]
        fun x => c a * S (f a) x + 1 * S (fun y => ∑ k ∈ s, c k * f k y) x :=
      hS.1 (c a) 1 (f a) (fun y => ∑ k ∈ s, c k * f k y)
    refine h5.trans ?_
    filter_upwards [ih] with x hx
    rw [hx, Finset.sum_insert ha]; ring

lemma sum_sqrt_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ s, Real.sqrt (a i) ≤ Real.sqrt (s.card * ∑ i ∈ s, a i) := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => Real.sqrt (a i))
  simp only [Real.sq_sqrt (ha _)] at h
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg (a i))]
  exact Real.sqrt_le_sqrt h

/-- The finite-dimensional vector estimate, by Rademacher averaging. -/
lemma vector_finite (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hpos : IsPositiveMarkovOperator π P) (hS : IsSlowProjection π P t S) (ht : 1 ≤ t)
    (hmix : GeneralMixTimeTwoLe η π P t) (hη : 0 < η) {n : ℕ} (h : Fin n → X → ℂ)
    (hL4 : ∀ k, MemLp (h k) 4 π)
    (hQi : Integrable (fun x => (∑ k, ‖h k x‖ ^ 2) ^ 2) π) :
    ∑ k, ∫ x, ‖S (h k) x‖ ^ 2 ∂π ≤
      32 * Real.sqrt 3 * Real.sqrt η * Real.sqrt (∫ x, (∑ k, ‖h k x‖ ^ 2) ^ 2 ∂π) := by
  set F : (Fin n → Bool) → X → ℂ := fun ε y => ∑ k, sgn (ε k) * h k y with hF_def
  have hFL4 : ∀ ε, MemLp (F ε) 4 π := fun ε => by
    have : MemLp (fun y => ∑ k, sgn (ε k) * h k y) 4 π :=
      memLp_finsetSum _ fun k _ => (hL4 k).const_mul _
    exact this
  have hL2 : ∀ k, MemLp (h k) 2 π := fun k => (hL4 k).mono_exponent (by norm_num)
  have hSL2 : ∀ k, MemLp (S (h k)) 2 π := fun k => hS.2.1 _ (hL2 k)
  have hSF : ∀ ε, S (F ε) =ᵐ[π] fun x => ∑ k, sgn (ε k) * S (h k) x := fun ε =>
    S_finsum hS Finset.univ (fun k => sgn (ε k)) h
  have hsumL2 : ∀ ε : Fin n → Bool, MemLp (fun x => ∑ k, sgn (ε k) * S (h k) x) 2 π :=
    fun ε => memLp_finsetSum _ fun k _ => (hSL2 k).const_mul _
  set Q := ∫ x, (∑ k, ‖h k x‖ ^ 2) ^ 2 ∂π with hQ_def
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => by positivity
  -- the averaged identity
  have hA : ∑ ε : Fin n → Bool, ∫ x, ‖S (F ε) x‖ ^ 2 ∂π =
      2 ^ n * ∑ k, ∫ x, ‖S (h k) x‖ ^ 2 ∂π := by
    have e1 : ∀ ε, ∫ x, ‖S (F ε) x‖ ^ 2 ∂π = ∫ x, ‖∑ k, sgn (ε k) * S (h k) x‖ ^ 2 ∂π :=
      fun ε => integral_congr_ae ((hSF ε).mono fun x hx => by simp only [hx])
    simp_rw [e1]
    rw [← integral_finsetSum _ fun ε _ => (hsumL2 ε).integrable_norm_pow (by norm_num)]
    simp_rw [rad_sq]
    rw [integral_const_mul, integral_finsetSum _ fun k _ =>
      (hSL2 k).integrable_norm_pow (by norm_num)]
  -- each term by the scalar estimate
  have hB : ∀ ε, ∫ x, ‖S (F ε) x‖ ^ 2 ∂π ≤
      32 * Real.sqrt η * Real.sqrt (∫ x, ‖F ε x‖ ^ 4 ∂π) := fun ε =>
    L4_scalar hinv hrev hpos hS ht hmix hη (hFL4 ε)
  have h4i : ∀ ε, Integrable (fun x => ‖F ε x‖ ^ 4) π := fun ε =>
    (hFL4 ε).integrable_norm_pow (by norm_num)
  have hC : ∑ ε : Fin n → Bool, ∫ x, ‖F ε x‖ ^ 4 ∂π ≤ 3 * 2 ^ n * Q := by
    rw [← integral_finsetSum _ fun ε _ => h4i ε, hQ_def, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun ε _ => h4i ε) (hQi.const_mul _)
      fun x => ?_
    exact rad_four n (fun k => h k x)
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := card_bool_fun n
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hD : ∑ ε : Fin n → Bool, Real.sqrt (∫ x, ‖F ε x‖ ^ 4 ∂π) ≤
      Real.sqrt (2 ^ n * (3 * 2 ^ n * Q)) := by
    refine (sum_sqrt_le Finset.univ _ fun ε => integral_nonneg fun x => by positivity).trans ?_
    rw [hcard]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hC h2n.le)
  have hE : Real.sqrt (2 ^ n * (3 * 2 ^ n * Q)) = 2 ^ n * (Real.sqrt 3 * Real.sqrt Q) := by
    rw [show (2:ℝ) ^ n * (3 * 2 ^ n * Q) = (2 ^ n) ^ 2 * (3 * Q) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq h2n.le, Real.sqrt_mul (by norm_num)]
  have hmain : 2 ^ n * ∑ k, ∫ x, ‖S (h k) x‖ ^ 2 ∂π ≤
      2 ^ n * (32 * Real.sqrt 3 * Real.sqrt η * Real.sqrt Q) := by
    rw [← hA]
    calc ∑ ε : Fin n → Bool, ∫ x, ‖S (F ε) x‖ ^ 2 ∂π
        ≤ ∑ ε : Fin n → Bool, 32 * Real.sqrt η * Real.sqrt (∫ x, ‖F ε x‖ ^ 4 ∂π) :=
          Finset.sum_le_sum fun ε _ => hB ε
      _ = 32 * Real.sqrt η * ∑ ε : Fin n → Bool, Real.sqrt (∫ x, ‖F ε x‖ ^ 4 ∂π) := by
          rw [Finset.mul_sum]
      _ ≤ 32 * Real.sqrt η * Real.sqrt (2 ^ n * (3 * 2 ^ n * Q)) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 2 ^ n * (32 * Real.sqrt 3 * Real.sqrt η * Real.sqrt Q) := by rw [hE]; ring
  exact le_of_mul_le_mul_left hmain h2n


lemma vector_finset (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hpos : IsPositiveMarkovOperator π P) (hS : IsSlowProjection π P t S) (ht : 1 ≤ t)
    (hmix : GeneralMixTimeTwoLe η π P t) (hη : 0 < η) {ι : Type*} (s : Finset ι)
    (h : ι → X → ℂ) (hL4 : ∀ k, MemLp (h k) 4 π)
    (hQi : Integrable (fun x => (∑ k ∈ s, ‖h k x‖ ^ 2) ^ 2) π) :
    ∑ k ∈ s, ∫ x, ‖S (h k) x‖ ^ 2 ∂π ≤
      32 * Real.sqrt 3 * Real.sqrt η * Real.sqrt (∫ x, (∑ k ∈ s, ‖h k x‖ ^ 2) ^ 2 ∂π) := by
  set e := s.equivFin
  have hre : ∀ F : ι → ℝ, ∑ k : Fin s.card, F (e.symm k : ι) = ∑ k ∈ s, F k := fun F => by
    rw [e.symm.sum_comp (fun i : s => F i), Finset.sum_coe_sort s F]
  have hpt : ∀ x, ∑ k : Fin s.card, ‖h (e.symm k) x‖ ^ 2 = ∑ k ∈ s, ‖h k x‖ ^ 2 :=
    fun x => hre (fun k => ‖h k x‖ ^ 2)
  have hQi' : Integrable (fun x => (∑ k : Fin s.card, ‖h (e.symm k) x‖ ^ 2) ^ 2) π := by
    simp_rw [hpt]
    exact hQi
  have := vector_finite hinv hrev hpos hS ht hmix hη (fun k => h (e.symm k))
    (fun k => hL4 _) hQi'
  simp_rw [hpt] at this
  rw [hre (fun k => ∫ x, ‖S (h k) x‖ ^ 2 ∂π)] at this
  exact this

end Vec

/-! ### H. Separable Hilbert spaces -/

lemma countable_of_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) :
    Countable ι := by
  have hdisj : (Set.univ : Set ι).PairwiseDisjoint (fun i => Metric.ball (v i) (1 / 2)) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have h1 : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j) ≤ dist (v i) x + dist x (v j) := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (by rw [dist_comm]; exact hxi) hxj
        _ = 1 := by norm_num
    have h2 : ‖v i - v j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hij]
      norm_num
    rw [dist_eq_norm] at h1
    nlinarith [norm_nonneg (v i - v j)]
  have := hdisj.countable_of_isOpen (fun i _ => Metric.isOpen_ball)
    (fun i _ => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  exact Set.countable_univ_iff.1 this

lemma parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (v : H) :
    ENNReal.ofReal ‖v‖ ^ 2 = ∑' i, ENNReal.ofReal ‖inner ℂ (b i) v‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (b.repr v)
  rw [b.repr.norm_map] at h1
  simp only [b.repr_apply_apply, ENNReal.toReal_ofNat, Real.rpow_two] at h1
  have hs : Summable fun i => ‖inner ℂ (b i) v‖ ^ 2 := by
    have := (lp.memℓp (b.repr v)).summable hp
    simpa [b.repr_apply_apply, Real.rpow_two] using this
  rw [← ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs, h1]


lemma real_final {η Q : ℝ} (hη : 0 < η) (hQ : 0 ≤ Q) :
    (32 * Real.sqrt 3 * Real.sqrt η * Real.sqrt Q) ^ (1 / 2 : ℝ) ≤
      8 * η ^ (1 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have h1 : (η ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, Real.sqrt_eq_rpow]; norm_num
  have h2 : (Q ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ, Real.sqrt_eq_rpow]; norm_num
  have h3 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, h1, h2]
  have h4 : 0 ≤ Real.sqrt η * Real.sqrt Q := by positivity
  nlinarith

section Main

variable {t : ℕ} {S : (X → ℂ) → X → ℂ} {η : ℝ}

lemma main_bound (hinv : Kernel.Invariant P π) (hrev : Kernel.IsReversible P π)
    (hpos : IsPositiveMarkovOperator π P) (hS : IsSlowProjection π P t S) (ht : 1 ≤ t)
    (hmix : GeneralMixTimeTwoLe η π P t) (hη : 0 < η)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {SA : (X → H) → X → H}
    (hT : IsTensorExtension π S SA) {Ψ : X → H} (hΨ : AEStronglyMeasurable Ψ π) :
    generalJointL2 π (SA Ψ) ≤
      ENNReal.ofReal 8 * ENNReal.ofReal (η ^ (1 / 4 : ℝ)) * generalJointL4 π Ψ := by
  unfold generalJointL2 generalJointL4
  set I4 := ∫⁻ x, ENNReal.ofReal ‖Ψ x‖ ^ 4 ∂π with hI4_def
  have hC0 : ENNReal.ofReal 8 * ENNReal.ofReal (η ^ (1 / 4 : ℝ)) ≠ 0 := by
    apply mul_ne_zero
    · simp
    · rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.rpow_pos_of_pos hη _
  by_cases hI4 : I4 = ⊤
  · rw [hI4, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hC0]
    exact le_top
  have hΨ4 : MemLp Ψ 4 π := by
    refine ⟨hΨ, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have : ∫⁻ x, ‖Ψ x‖ₑ ^ (4 : ℝ≥0∞).toReal ∂π = I4 := by
      rw [hI4_def]
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm]
      norm_num
    rw [this]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hI4
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have : Countable w := countable_of_orthonormal b.orthonormal
  set h : w → X → ℂ := fun i x => inner ℂ (b i) (Ψ x) with hh_def
  have hh4 : ∀ i, MemLp (h i) 4 π := fun i => by
    have := (innerSL ℂ (b i)).comp_memLp' hΨ4
    exact this
  have hTi : ∀ i, ∀ᵐ x ∂π, inner ℂ (b i) (SA Ψ x) = S (h i) x := fun i => by
    have := hT Ψ (innerSL ℂ (b i))
    simpa using this
  have hTall : ∀ᵐ x ∂π, ∀ i, inner ℂ (b i) (SA Ψ x) = S (h i) x := ae_all_iff.2 hTi
  have hSL2 : ∀ i, MemLp (S (h i)) 2 π := fun i =>
    hS.2.1 _ ((hh4 i).mono_exponent (by norm_num))
  have hstep1 : ∫⁻ x, ENNReal.ofReal ‖SA Ψ x‖ ^ 2 ∂π =
      ∑' i, ∫⁻ x, ENNReal.ofReal ‖S (h i) x‖ ^ 2 ∂π := by
    rw [← lintegral_tsum (fun i => ((hSL2 i).1.norm.aemeasurable.ennreal_ofReal.pow_const 2))]
    refine lintegral_congr_ae ?_
    filter_upwards [hTall] with x hx
    rw [parseval b (SA Ψ x)]
    congr 1
    funext i
    rw [hx i]
  set Q := ∫ x, ‖Ψ x‖ ^ 4 ∂π with hQ_def
  have hQi : Integrable (fun x => ‖Ψ x‖ ^ 4) π := hΨ4.integrable_norm_pow (by norm_num)
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => by positivity
  have hI4Q : I4 = ENNReal.ofReal Q := by
    rw [hQ_def, ofReal_integral_eq_lintegral_ofReal hQi
      (Filter.Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
  set A := 32 * Real.sqrt 3 * Real.sqrt η * Real.sqrt Q with hA_def
  have hfin : ∀ s : Finset w, ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal ‖S (h i) x‖ ^ 2 ∂π ≤
      ENNReal.ofReal A := by
    intro s
    have e1 : ∀ i, ∫⁻ x, ENNReal.ofReal ‖S (h i) x‖ ^ 2 ∂π =
        ENNReal.ofReal (∫ x, ‖S (h i) x‖ ^ 2 ∂π) := fun i => by
      rw [ofReal_integral_eq_lintegral_ofReal ((hSL2 i).integrable_norm_pow (by norm_num))
        (Filter.Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [e1]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun x => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hbes : ∀ x, ∑ i ∈ s, ‖h i x‖ ^ 2 ≤ ‖Ψ x‖ ^ 2 := fun x =>
      Orthonormal.sum_inner_products_le (Ψ x) b.orthonormal
    have hbes2 : ∀ x, (∑ i ∈ s, ‖h i x‖ ^ 2) ^ 2 ≤ ‖Ψ x‖ ^ 4 := fun x => by
      have h0 : 0 ≤ ∑ i ∈ s, ‖h i x‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
      calc (∑ i ∈ s, ‖h i x‖ ^ 2) ^ 2 ≤ (‖Ψ x‖ ^ 2) ^ 2 := pow_le_pow_left₀ h0 (hbes x) 2
        _ = ‖Ψ x‖ ^ 4 := by ring
    have hsqm : AEStronglyMeasurable (fun x => (∑ i ∈ s, ‖h i x‖ ^ 2) ^ 2) π := by
      have : AEStronglyMeasurable (fun x => ∑ i ∈ s, ‖h i x‖ ^ 2) π :=
        Finset.aestronglyMeasurable_fun_sum s fun i _ => (hh4 i).1.norm.pow 2
      exact this.pow 2
    have hsqi : Integrable (fun x => (∑ i ∈ s, ‖h i x‖ ^ 2) ^ 2) π :=
      Integrable.mono' hQi hsqm (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hbes2 x)
    refine (vector_finset hinv hrev hpos hS ht hmix hη s h hh4 hsqi).trans ?_
    rw [hA_def]
    gcongr
    exact integral_mono hsqi hQi hbes2
  have hstep2 : ∑' i, ∫⁻ x, ENNReal.ofReal ‖S (h i) x‖ ^ 2 ∂π ≤ ENNReal.ofReal A :=
    ENNReal.summable.tsum_le_of_sum_le hfin
  have hA0 : 0 ≤ A := by positivity
  rw [hstep1, hI4Q]
  calc (∑' i, ∫⁻ x, ENNReal.ofReal ‖S (h i) x‖ ^ 2 ∂π) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal A) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hstep2 (by norm_num)
    _ = ENNReal.ofReal (A ^ (1 / 2 : ℝ)) := ENNReal.ofReal_rpow_of_nonneg hA0 (by norm_num)
    _ ≤ ENNReal.ofReal (8 * η ^ (1 / 4 : ℝ) * Q ^ (1 / 4 : ℝ)) :=
        ENNReal.ofReal_le_ofReal (real_final hη hQ0)
    _ = ENNReal.ofReal 8 * ENNReal.ofReal (η ^ (1 / 4 : ℝ)) * (ENNReal.ofReal Q) ^ (1 / 4 : ℝ) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hQ0 (by norm_num)]

end Main

end ThmThreeOne

open QVolKLS.Supplement
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- R. Zhang, arXiv:2610.04987 (held version, sha256 eee7a45e…), **Theorem 3.1
(Slow-spectrum bound from uniform warm-start mixing)**, p.24, display (14), proved on pp.25–26.

For an arbitrary measurable state space, a positive, ergodic, reversible Markov operator with
stationary probability law `pi`, uniform two-warm mixing error `eta` by time `t ≥ 1`, and its
nonstationary spectral projection above `1 - 1/(2t)`, the tensor-extended slow component of every
vector with separable auxiliary Hilbert space has `L²` norm at most an absolute constant times
`eta¹ᐟ⁴` times its homogeneous vector-valued `L⁴` norm.

**Formalization Note.** The vector is represented after the unitary density identification `J_pi`,
so the displayed action is `Pi_slow ⊗ I_A`; this removes `J_pi` and its adjoint from the formula
without changing any instance. Nonintegrable fourth moments have value `+∞`. The predicate
`IsSlowProjection` also covers every orthogonal projection realizing the same slow/fast split,
including either allocation of threshold eigenspace; the paper's canonical projection is one case.
-/
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [MeasurableSpace X] (pi : Measure X) [IsProbabilityMeasure pi]
        (P : Kernel X X) [IsMarkovKernel P],
        Kernel.Invariant P pi → Kernel.IsReversible P pi →
        IsPositiveMarkovOperator pi P → IsErgodicMarkovOperator pi P →
        ∀ (eta : ℝ) (t : ℕ), 0 < eta → eta < 1 / 2 → 1 ≤ t →
          GeneralMixTimeTwoLe eta pi P t →
          ∀ S : (X → ℂ) → X → ℂ, IsSlowProjection pi P t S →
            ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
              [TopologicalSpace.SeparableSpace H] (SA : (X → H) → X → H),
              IsTensorExtension pi S SA →
              ∀ Psi : X → H, AEStronglyMeasurable Psi pi →
                AEStronglyMeasurable (SA Psi) pi →
                generalJointL2 pi (SA Psi) ≤
                  ENNReal.ofReal C * ENNReal.ofReal (eta ^ (1 / 4 : ℝ)) * generalJointL4 pi Psi := by
  refine ⟨8, by norm_num, ?_⟩
  intro X _ pi _ P _ hinv hrev hpos _herg eta t heta _ ht hmix S hS H _ _ _ _ SA hT Psi hPsi _
  exact ThmThreeOne.main_bound hinv hrev hpos hS ht hmix heta hT hPsi
