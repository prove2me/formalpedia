-- Prove2me | solution 1 for GlobalTheory.HeisCoord.actV_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:22.534998+00:00
-- url     : https://prove2.me/submissions/3e049bbd-146c-42bf-b34a-bdb93daff4d7

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Theorems.hex_d2.hex_f9.Thm_GlobalTheory_BesselChar_inv_fix_vec
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}
variable {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.HeisCoord
theorem _root_.solution {g : GA D B} (n : GA D B) {v : B.V} (hv : Formalism.L2.Theta.mt B g *ᵥ vecA B v = vecA B v) :
    actV B (g * n * g⁻¹) v = Formalism.L2.Theta.mt B g *ᵥ actV B n v := by
  unfold actV
  rw [BesselChar.mt_mul, BesselChar.mt_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    BesselChar.inv_fix_vec (BesselChar.mt_inv_mul B g) hv]
end GlobalTheory.HeisCoord
