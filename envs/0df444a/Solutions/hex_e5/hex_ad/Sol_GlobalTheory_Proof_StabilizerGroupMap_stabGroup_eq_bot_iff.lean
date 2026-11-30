-- Prove2me | solution 1 for GlobalTheory.Proof.StabilizerGroupMap.stabGroup_eq_bot_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:33:18.219135+00:00
-- url     : https://prove2.me/submissions/c3f7ea6d-e22c-40e6-81e8-75cae556328b

import Mathlib
import Definitions.hex_5f.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ColumnStabiliser
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_84.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabilizerGroupMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.StabilizerGroupMap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.Proof.StabilizerGroupMap
theorem _root_.solution (D : D7) (Lv : LevelData D) (u : D.what₂.Word)
    (y : GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser.GAf D) :
    GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser.stabGroup D Lv u y = ⊥ ↔ GlobalTheory.IndefiniteRowSideFullHecke.ColumnStabiliser.colStab D Lv u y = ⊥ := by
  rw [stabGroup_eq_map, Subgroup.map_eq_bot_iff_of_injective _ (bc_inclE_injective D)]
end GlobalTheory.Proof.StabilizerGroupMap
