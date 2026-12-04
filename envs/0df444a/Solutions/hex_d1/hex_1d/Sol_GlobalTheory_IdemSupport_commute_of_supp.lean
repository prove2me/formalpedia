-- Prove2me | solution 1 for GlobalTheory.IdemSupport.commute_of_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:05:53.311972+00:00
-- url     : https://prove2.me/submissions/1528da6d-c02e-4427-add2-1fbe87652ef6

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IdemSupport
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.IdemSupport
theorem _root_.solution {f f' : A} (h : f * f' = 0) {g g' : Matrix n n A}
    (hg : ∀ i j, f * (g - 1) i j = (g - 1) i j) (hg' : ∀ i j, f' * (g' - 1) i j = (g' - 1) i j) :
    g * g' = g' * g := by
  have e1 : f • (g - 1) = g - 1 := Matrix.ext hg
  have e2 : f' • (g' - 1) = g' - 1 := Matrix.ext hg'
  have e3 : (g - 1) * (g' - 1) = 0 := by
    rw [← e1, ← e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, zero_smul]
  have e4 : (g' - 1) * (g - 1) = 0 := by
    rw [← e1, ← e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm f' f, h, zero_smul]
  have : g * g' - g' * g = (g - 1) * (g' - 1) - (g' - 1) * (g - 1) := by noncomm_ring
  rw [← sub_eq_zero, this, e3, e4, sub_zero]
end GlobalTheory.IdemSupport
