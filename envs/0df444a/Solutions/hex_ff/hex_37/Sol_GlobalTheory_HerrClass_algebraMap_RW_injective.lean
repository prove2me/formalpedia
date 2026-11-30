-- Prove2me | solution 1 for GlobalTheory.HerrClass.algebraMap_RW_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:15:54.406583+00:00
-- url     : https://prove2.me/submissions/a7a65cd7-7d31-4812-aff8-bbc5afd2c429

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HerrClass
theorem _root_.solution (LL : FinExt l) :
    Function.Injective (algebraMap ↥(OL LL) (RW LL)) := by
  haveI : Module.Flat ℤ_[l] ↥(OL LL) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro x ⟨⟨a, ha⟩, hx⟩
    have h1 : algebraMap ℤ_[l] ↥(OL LL) a * x = 0 := by rw [← Algebra.smul_def]; exact hx
    rcases mul_eq_zero.1 h1 with h | h
    · exfalso
      apply nonZeroDivisors.ne_zero ha
      have h2 : algebraMap ℚ_[l] ↥LL.1 (a : ℚ_[l]) = 0 := congrArg Subtype.val h
      exact PadicInt.coe_eq_zero.1 ((map_eq_zero _).1 h2)
    · exact h
  have h : Function.Injective (algebraMap ℤ_[l] (WCb l)) :=
    (WittVector.map_injective _ (ZMod.castHom (dvd_refl l) (Cb l)).injective).comp
      (WittVector.equiv l).symm.injective
  exact Algebra.TensorProduct.includeLeft_injective (S := ↥(OL LL)) h
end GlobalTheory.HerrClass
