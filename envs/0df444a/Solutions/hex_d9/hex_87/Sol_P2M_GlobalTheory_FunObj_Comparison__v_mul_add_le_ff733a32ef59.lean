-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__v_mul_add_le_ff733a32ef59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:12.54618+00:00
-- url     : https://prove2.me/submissions/c4ea7bca-6c67-4c4a-8bf3-6e5935544100

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution {w : Pl D.host.E} {z e a b : EAf D} {c : WithZero (Multiplicative ℤ)} (h : z = e * (a + b))
    (he : cpt (D := D) w e = 1) (ha : Valued.v (cpt (D := D) w a) ≤ c) (hb : Valued.v (cpt (D := D) w b) ≤ c) :
    Valued.v (cpt (D := D) w z) ≤ c := by
  rw [h, RingHom.map_mul, he, one_mul, RingHom.map_add]
  exact Valuation.map_add_le _ ha hb
end GlobalTheory.FunObj.Comparison₂
