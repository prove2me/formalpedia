-- Prove2me | solution 1 for GlobalTheory.SiegelPoint.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:40:40.283483+00:00
-- url     : https://prove2.me/submissions/2539798b-e380-4556-8704-f79dccc449e3

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_b8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmFamilyFiniteUnramifiedOverSiegelFamily
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Definitions.hex_69.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfCommonGenericFibre
import Definitions.hex_9d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtensionSemiAbelianDiscreteValuationRing
import Definitions.hex_70.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliExistenceAndModuliScheme
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnramifiedQuasiFiniteOfTangent
import Definitions.hex_12.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsometryPrimitiveRootBijectiveModN
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValuationSubringComplexPrimeMemNonunits
import Definitions.hex_04.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBaseChangeModel
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_46.hex_a8.Thm_GlobalTheory_Moduli_jointExistence_and_moduliScheme
import Theorems.hex_16.hex_dc.Thm_GlobalTheory_exists_valuationSubring_complex_prime_mem_nonunits
import Theorems.hex_c3.hex_bf.Thm_ReciprocityTheory_L2DbarEstimates_F_choice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelPoint
open GlobalTheory.LevCover GlobalTheory.TorsionSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
namespace GlobalTheory.SiegelPoint
theorem _root_.solution (hr : 1 ≤ D.p + D.q) (Xo : Moduli D l) (c : Coeff l) :
    ∃ (O : Type) (_ : CommRing O) (β : O →+* c.F), Nonempty (Model Xo c β) := by
  classical
  obtain ⟨hP, hN⟩ := GlobalTheory.Moduli.jointExistence_and_moduliScheme
  obtain ⟨Y, -⟩ := hP.2 E H D hr (Function.update (fun l' => Classical.choice (hN E H D l' hr)) l Xo)
  obtain ⟨W, hW⟩ := GlobalTheory.exists_valuationSubring_complex_prime_mem_nonunits 2 Nat.prime_two
  have hg : l.GoodAt 2 := by
    rw [Level.GoodAt, Nat.factorization_eq_zero_of_not_dvd l.odd.not_two_dvd_nat, pow_zero, Nat.div_one]
    exact l.three_le
  have h : Nonempty (Model (Function.update (fun l' => Classical.choice (hN E H D l' hr)) l Xo l) c
      (c.V W).subtype) := ⟨Y 2 W Nat.prime_two hW ⟨l, c, hg⟩⟩
  rw [Function.update_self] at h
  exact ⟨_, _, _, h⟩
end GlobalTheory.SiegelPoint
