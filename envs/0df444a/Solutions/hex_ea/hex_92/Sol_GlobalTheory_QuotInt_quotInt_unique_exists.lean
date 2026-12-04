-- Prove2me | solution 1 for GlobalTheory.QuotInt.quotInt_unique_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:00:35.235446+00:00
-- url     : https://prove2.me/submissions/296bdb19-57b7-4417-9d52-8b797b293cc8

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulusStatement
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralParabolicUnfolding
import Theorems.hex_0e.hex_e5.Thm_GlobalTheory_QuotInt_sb_right
import Theorems.hex_e4.hex_88.Thm_GlobalTheory_QuotInt_integral_eq_zero_of_avg
import Theorems.hex_b4.hex_7e.Thm_GlobalTheory_QuotInt_exists_avg
import Theorems.hex_ec.hex_57.Thm_GlobalTheory_QuotInt_continuous_embX
import Theorems.hex_b4.hex_6e.Thm_GlobalTheory_QuotInt_compact_preimage
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_RootEx_Radical_Uni_mul
import Theorems.hex_a7.hex_90.Thm_GlobalTheory_RootEx_Radical_unipotent_radical_basic
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_ce.hex_28.Thm_GlobalTheory_SplitWeil_volGL_haar
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_14.hex_49.Thm_GlobalTheory_T_rootExchangeUnipotent_haar_and_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.QuotInt
namespace GlobalTheory.QuotInt
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n : Type) [Fintype n] [DecidableEq n] (c p : ℕ) (_ : 1 ≤ p) (_ : p ≤ c) (ν : Measure k) [ν.IsAddHaarMeasure] (μX : Measure (GL n k)) [μX.IsHaarMeasure] (μG : Measure (GL (n ⊕ Fin c) k)) [μG.IsHaarMeasure] (f : GL (n ⊕ Fin c) k → ℂ), (∀ z z', IsQuotInt ν μX μG p f z → IsQuotInt ν μX μG p f z' → z = z') ∧ (IsLocallyConstant f → (∃ Ω, IsCompact Ω ∧ ∀ h, f h ≠ 0 → ∃ r ∈ R k n c p, ∃ w ∈ Ω, h = r * w) → (∀ (x : GL n k), ∀ u ∈ N k n c p, ∀ h, f (embX c x * u * h) = ((nabs k (Matrix.GeneralLinearGroup.det x) ^ ((c : ℝ) + 1 - 2 * p) : ℝ) : ℂ) * f h) → ∃ z, IsQuotInt ν μX μG p f z) := by
  intro k _ _ _ _ _ _ n _ _ c p hp hpc ν _ μX _ μG _ f
  classical
  obtain ⟨bX, lX, sX, -, -, -, hXH, hXR⟩ := GlobalTheory.SplitWeil.volGL_haar k n ν
  obtain ⟨bG, lG, sG, hKc, hKo, -⟩ := GlobalTheory.SplitWeil.volGL_haar k (n ⊕ Fin c) ν
  obtain ⟨hN, -, hH, hRi, hconj⟩ := GlobalTheory.T.rootExchangeUnipotent_haar_and_modulus k n c p hp hpc ν
  obtain ⟨-, -, -, hnorm, hdec, -⟩ := GlobalTheory.RootEx.Radical.unipotent_radical_basic k n c p
  haveI : LocallyCompactSpace (N k n c p) := hN.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology (N k n c p) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SigmaFinite (volN ν n c p) := Measure.IsHaarMeasure.sigmaFinite _
  haveI : μX.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul μX (volGL ν n)]
    infer_instance
  let Λ : (GL (n ⊕ Fin c) k → ℂ) → ℂ := fun φ =>
    ∫ g, (∫ u : N k n c p, φ (embX c g * (u : GL (n ⊕ Fin c) k)) ∂(volN ν n c p)) ∂μX
  have hm : Continuous (fun z : GL n k × N k n c p => embX c z.1 * (z.2 : GL (n ⊕ Fin c) k)) :=
    (continuous_embX.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hsupp : ∀ φ ∈ SB (GL (n ⊕ Fin c) k),
      HasCompactSupport (fun z : GL n k × N k n c p => φ (embX c z.1 * (z.2 : GL (n ⊕ Fin c) k))) := by
    intro φ hφ
    obtain ⟨D, hD, h⟩ := compact_preimage hN hφ.2
    exact HasCompactSupport.intro hD fun z hz => image_eq_zero_of_notMem_tsupport fun h' => hz (h z h')
  have hint : ∀ φ ∈ SB (GL (n ⊕ Fin c) k), Integrable
      (fun z : GL n k × N k n c p => φ (embX c z.1 * (z.2 : GL (n ⊕ Fin c) k))) (μX.prod (volN ν n c p)) :=
    fun φ hφ => (hφ.1.continuous.comp hm).integrable_of_hasCompactSupport (hsupp φ hφ)
  have hprod : ∀ φ ∈ SB (GL (n ⊕ Fin c) k), Λ φ =
      ∫ z : GL n k × N k n c p, φ (embX c z.1 * (z.2 : GL (n ⊕ Fin c) k)) ∂(μX.prod (volN ν n c p)) :=
    fun φ hφ => (integral_prod _ (hint φ hφ)).symm
  have hadd : ∀ φ ∈ SB _, ∀ ψ ∈ SB _, Λ (φ + ψ) = Λ φ + Λ ψ := by
    intro φ hφ ψ hψ
    rw [hprod _ hφ, hprod _ hψ, hprod _ (add_mem hφ hψ), ← integral_add (hint φ hφ) (hint ψ hψ)]
    rfl
  have hsmul : ∀ (a : ℂ) φ, Λ (fun g => a * φ g) = a * Λ φ := by
    intro a φ
    simp only [Λ, integral_const_mul]
  have hmem : ∀ (g : GL n k) (u : N k n c p), embX c g * (u : GL (n ⊕ Fin c) k) ∈ R k n c p :=
    fun g u => mul_mem (Subgroup.mem_sup_left ⟨g, rfl⟩) (Subgroup.mem_sup_right u.2)
  have hcongr : ∀ φ ψ, (∀ r ∈ R k n c p, φ r = ψ r) → Λ φ = Λ ψ := by
    intro φ ψ h
    simp only [Λ, fun g u => h _ (hmem g u)]
  have hleft : ∀ r ∈ R k n c p, ∀ φ, Λ (fun g => φ (r * g)) = Λ φ := by
    intro r hr φ
    obtain ⟨⟨x, u₀⟩, rfl, -⟩ := hdec r hr
    simp only [Λ]
    rw [← integral_mul_left_eq_self
      (fun g => ∫ u : N k n c p, φ (embX c g * (u : GL (n ⊕ Fin c) k)) ∂(volN ν n c p)) x]
    congr 1; ext g
    rw [← integral_mul_left_eq_self (fun u : N k n c p => φ (embX c (x * g) * (u : GL (n ⊕ Fin c) k)))
      ⟨_, (hnorm g⁻¹ _ u₀.2).1⟩]
    congr 1; ext u
    simp [mul_assoc]
  have hpos : ∀ φ ∈ SB _, (∀ g, φ g = 0 ∨ φ g = 1) → (∃ r ∈ R k n c p, φ r = 1) → Λ φ ≠ 0 := by
    rintro φ hφ h01 ⟨r, hr, h1⟩
    obtain ⟨z₀, rfl, -⟩ := hdec r hr
    rw [hprod _ hφ]
    set V : Set (GL n k × N k n c p) := {z | φ (embX c z.1 * (z.2 : GL (n ⊕ Fin c) k)) = 1} with hV
    have hVo : IsOpen V := (hφ.1.comp_continuous hm).isOpen_fiber 1
    have hVs : V ⊆ tsupport (fun z : GL n k × N k n c p => φ (embX c z.1 * (z.2 : GL (n ⊕ Fin c) k))) := by
      intro z hz
      apply subset_tsupport
      rw [Function.mem_support, show φ _ = 1 from hz]
      exact one_ne_zero
    have hfin : (μX.prod (volN ν n c p)) V ≠ ⊤ :=
      ((measure_mono hVs).trans_lt (IsCompact.measure_lt_top (hsupp φ hφ))).ne
    have hne : (μX.prod (volN ν n c p)) V ≠ 0 := hVo.measure_ne_zero _ ⟨z₀, h1⟩
    have : (fun z : GL n k × N k n c p => φ (embX c z.1 * (z.2 : GL (n ⊕ Fin c) k))) =
        V.indicator (fun _ => (1 : ℂ)) := by
      ext z
      by_cases hz : z ∈ V
      · rw [Set.indicator_of_mem hz]; exact hz
      · rw [Set.indicator_of_notMem hz]; exact (h01 _).resolve_right hz
    rw [this, integral_indicator_const _ hVo.measurableSet]
    simp [Measure.real, ENNReal.toReal_eq_zero_iff, hfin, hne]
  refine ⟨?_, fun hf ⟨Ω, hΩ, hs⟩ hequiv => ?_⟩
  · rintro z z' ⟨F, hF, hF1, rfl⟩ ⟨F', hF', hF1', rfl⟩
    have h := integral_eq_zero_of_avg μG _ hKo hKc _ Λ hadd hsmul hcongr hleft hpos (sub_mem hF hF') (by
      intro h
      have := hadd _ (sb_right (sub_mem hF hF') h) _ (sb_right hF' h)
      rw [show ((fun g => (F - F') (g * h)) + fun g => F' (g * h)) = fun g => F (g * h) by ext; simp] at this
      have e1 : Λ (fun g => F (g * h)) = f h := (hF1 h).symm
      have e2 : Λ (fun g => F' (g * h)) = f h := (hF1' h).symm
      rw [e1, e2] at this
      simpa using this)
    simp only [Pi.sub_apply] at h
    rwa [integral_sub (hF.1.continuous.integrable_of_hasCompactSupport hF.2)
      (hF'.1.continuous.integrable_of_hasCompactSupport hF'.2), sub_eq_zero] at h
  · obtain ⟨F, hF, h⟩ := exists_avg _ hKo hKc _ Λ hsmul hcongr hpos hf hΩ hs (by
      intro r hr
      obtain ⟨⟨x, u₀⟩, rfl, -⟩ := hdec r hr
      have hpos' : ∀ y, 0 < nabs k y := fun y => by
        simp only [nabs]; exact_mod_cast distribHaarChar_pos
      refine ⟨_, ?_, fun φ => ?_, hequiv x u₀ u₀.2⟩
      · exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (hpos' _) _).ne'
      · simp only [Λ]
        rw [← integral_mul_right_eq_self
          (fun g => ∫ u : N k n c p, φ (embX c g * (u : GL (n ⊕ Fin c) k)) ∂(volN ν n c p)) x,
          ← integral_const_mul]
        congr 1; ext g
        have h1 := hconj x⁻¹ (fun y => φ (embX c g * embX c x * y * u₀))
        have h2 := integral_mul_right_eq_self (μ := volN ν n c p)
          (fun u : N k n c p => φ (embX c (g * x) * (u : GL (n ⊕ Fin c) k))) u₀
        have h3 : nabs k (Matrix.GeneralLinearGroup.det x⁻¹) = (nabs k (Matrix.GeneralLinearGroup.det x))⁻¹ := by
          simp [nabs]
        rw [h3, Real.inv_rpow (hpos' _).le, ← Real.rpow_neg (hpos' _).le, neg_neg, Complex.real_smul] at h1
        rw [← h2]
        simpa [mul_assoc] using h1)
    exact ⟨_, F, hF, h, rfl⟩
end GlobalTheory.QuotInt
