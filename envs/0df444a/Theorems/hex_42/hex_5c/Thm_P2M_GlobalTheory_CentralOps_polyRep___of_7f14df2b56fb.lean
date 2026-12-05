-- Prove2me | Theorems.hex_42.hex_5c.Thm_P2M_GlobalTheory_CentralOps_polyRep___of_7f14df2b56fb
-- name    : P2M_GlobalTheory_CentralOps_polyRep___of_7f14df2b56fb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:50:31.18792+00:00
-- url     : https://prove2.me/theorems/425c1336-f06a-51df-a0ab-5ae9fccc642d
-- title:
--   P2 M Global Theory Central Ops poly Rep   of 7f14df2b56fb: P2 M Global Theory Central Ops poly Rep   of 7f14df2b56fb
-- statement:
--   The P2 M Global Theory Central Ops poly Rep   of 7f14df2b56fb construction uses the P2 M Global Theory Central Ops poly Rep   of 7f14df2b56fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPlaceRep.lean#L142-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPlaceRep.lean#L142-L146

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_de.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsEnvelopingAlgHomUnitaryLieAlgebra
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentralOps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7}
open Classical

theorem P2M_GlobalTheory_CentralOps_polyRep___of_7f14df2b56fb (V : HSp D) (τ : D.what₂.Tau) (x : ℂ ⊗[ℝ] LieAt V τ) :
    polyRep V (UniversalEnvelopingAlgebra.ι ℂ (DirectSum.of (fun τ => ℂ ⊗[ℝ] LieAt V τ) τ x)) =
      placeRep V τ (UniversalEnvelopingAlgebra.ι ℂ x) := by sorry

alias «GlobalTheory».«CentralOps».«polyRep_ι_of» := P2M_GlobalTheory_CentralOps_polyRep___of_7f14df2b56fb
