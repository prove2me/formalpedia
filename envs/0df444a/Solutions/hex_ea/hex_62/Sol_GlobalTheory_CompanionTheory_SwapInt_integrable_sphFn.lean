-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapInt.integrable_sphFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:32:11.706483+00:00
-- url     : https://prove2.me/submissions/955b220c-c1f6-45ef-ad8d-aa677f0290d1

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
import Definitions.hex_10.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctional
import Theorems.hex_52.hex_9c.Thm_GlobalTheory_CompanionTheory_SwapInt_v_le_exp_iff
import Theorems.hex_56.hex_a8.Thm_GlobalTheory_CompanionTheory_SwapInt_sphFn_of_lt
import Theorems.hex_26.hex_1e.Thm_GlobalTheory_CompanionTheory_SwapInt_isLocallyConstant_sphFn
import Theorems.hex_45.hex_1a.Thm_GlobalTheory_CompanionTheory_SwapInt_real_ordBall_neg
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6d.hex_10.Thm_GlobalTheory_BorelUMod_UpLatIndex_mem_ordBall
import Theorems.hex_0c.hex_b7.Thm_GlobalTheory_BorelUMod_isCompact_vball
import Theorems.hex_af.hex_c4.Thm_GlobalTheory_BorelUMod_isOpen_vball
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot MeasureTheory
open GlobalTheory.BorelUMod GlobalTheory.BorelUMod.UpLatIndex GlobalTheory.LineUMod
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapInt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable [CompleteSpace L] [LocallyCompactSpace L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.CompanionTheory.SwapInt
theorem _root_.solution (h : IsUnramInv ϖ σ q) (μ : Measure L) [μ.IsAddHaarMeasure]
    (hμ : μ.real (ordBall L 0) = 1) {w : ℂ} (hw : ‖w‖ * (q : ℝ) ^ 2 < 1) :
    Integrable (sphFn (L := L) w) μ := by
  have hf : Continuous (sphFn (L := L) w) := (isLocallyConstant_sphFn h.2.2.2.1 w).continuous
  have hbm : ∀ k : ℤ, MeasurableSet (ordBall L k : Set L) := fun k => (isOpen_vball h.2.2.2.1 k).measurableSet
  have hbi : ∀ k : ℤ, IntegrableOn (sphFn (L := L) w) (ordBall L k : Set L) μ := fun k =>
    hf.continuousOn.integrableOn_compact (isCompact_vball h k)
  let s : ℕ → Set L := fun n => (ordBall L (-((n + 1 : ℕ) : ℤ)) : Set L) \ (ordBall L (-(n : ℤ)) : Set L)
  have hsm : ∀ n, MeasurableSet (s n) := fun n => (hbm _).diff (hbm _)
  have hval : ∀ n, ∀ x ∈ s n, ‖sphFn w x‖ = ‖w‖ ^ (n + 1) := by
    rintro n x ⟨h1, h2⟩
    have hx0 : x ≠ 0 := fun e => h2 (e ▸ zero_mem (ordBall L (-(n : ℤ))))
    have h3 := (v_le_exp_iff hx0 _).1 (mem_ordBall.1 h1)
    have h4 : ¬ (-(n : ℤ) ≤ ordL x) := fun e => h2 (mem_ordBall.2 ((v_le_exp_iff hx0 _).2 e))
    have h5 : ¬ Valued.v x ≤ 1 := by
      have := v_le_exp_iff hx0 0
      rw [neg_zero, WithZero.exp_zero] at this
      rw [this]; omega
    have h6 : -ordL x = ((n + 1 : ℕ) : ℤ) := by omega
    rw [sphFn_of_lt h5, h6, zpow_natCast, norm_pow]
  have hint : ∀ n, ∫ x in s n, ‖sphFn w x‖ ∂μ ≤ (‖w‖ * (q : ℝ) ^ 2) ^ (n + 1) := by
    intro n
    rw [setIntegral_congr_fun (hsm n) (hval n), setIntegral_const, smul_eq_mul, mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : μ.real (s n) ≤ μ.real (ordBall L (-((n + 1 : ℕ) : ℤ))) :=
      measureReal_mono Set.diff_subset (isCompact_vball h _).measure_ne_top
    rwa [real_ordBall_neg h μ, hμ, mul_one] at h1
  have hsum : Summable fun n => ∫ x in s n, ‖sphFn w x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hint ?_
    exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) hw)
  have hU : IntegrableOn (sphFn (L := L) w) (Set.iUnion s) μ :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun n => (hbi _).mono_set Set.diff_subset) hsum
  have hcov : (ordBall L 0 : Set L) ∪ Set.iUnion s = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ (ordBall L 0 : Set L)
    · exact Or.inl hx
    · refine Or.inr (Set.mem_iUnion.2 ⟨(-ordL x - 1).toNat, ?_⟩)
      have hx0 : x ≠ 0 := fun e => hx (e ▸ zero_mem (ordBall L 0))
      have h1 : ¬ (0 ≤ ordL x) := fun e => hx (mem_ordBall.2 ((v_le_exp_iff hx0 _).2 e))
      refine ⟨mem_ordBall.2 ((v_le_exp_iff hx0 _).2 (by omega)), fun e => ?_⟩
      have := (v_le_exp_iff hx0 _).1 (mem_ordBall.1 e)
      omega
  have := (hbi 0).union hU
  rwa [hcov, integrableOn_univ] at this
end GlobalTheory.CompanionTheory.SwapInt
