-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.HeckeUnit.card_fib_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:46.184022+00:00
-- url     : https://prove2.me/submissions/99851a59-de5e-4652-87f1-75a1b20d836f

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d3.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacter
import Theorems.hex_66.hex_db.Thm_GlobalTheory_CompanionTheory_PlaceBlocks_liesOver_iff
import Theorems.hex_36.hex_77.Thm_GlobalTheory_CompanionTheory_PlaceBlocks_mem_fib
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
open GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (v : Pl) : (fib K v).card ≤ 2 := by
  classical
  haveI : NoZeroSMulDivisors (𝓞 ℚ) (𝓞 K) := by
    have hinj : Function.Injective (algebraMap (𝓞 ℚ) (𝓞 K)) := by
      intro a b hab
      apply RingOfIntegers.ext
      apply (algebraMap ℚ K).injective
      exact congrArg (fun x : 𝓞 K => (x : K)) hab
    refine ⟨fun {a x} h => ?_⟩
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (hinj (h.trans (map_zero _).symm))
    · exact Or.inr h
  have h := Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K (p := v.asIdeal) v.ne_bot
  rw [h2] at h
  refine le_trans ?_ h
  rw [← Finset.card_image_of_injective (fib K v) (f := fun w : PlK K => w.asIdeal)
    (fun a b hab => HeightOneSpectrum.ext hab)]
  refine Finset.card_le_card fun P hP => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
  have hl : w.asIdeal.LiesOver v.asIdeal := (liesOver_iff w v).mpr (mem_fib.mp hw)
  rw [IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot]
  exact ⟨w.isPrime, hl⟩
end GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
