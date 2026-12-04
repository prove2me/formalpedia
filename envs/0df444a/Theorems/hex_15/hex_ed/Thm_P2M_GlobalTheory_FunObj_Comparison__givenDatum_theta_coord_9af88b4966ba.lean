-- Prove2me | Theorems.hex_15.hex_ed.Thm_P2M_GlobalTheory_FunObj_Comparison__givenDatum_theta_coord_9af88b4966ba
-- name    : P2M_GlobalTheory_FunObj_Comparison__givenDatum_theta_coord_9af88b4966ba
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:31:01.355796+00:00
-- url     : https://prove2.me/theorems/15ed4fb7-3371-54f8-ab8d-20a6bf1f6e8b
-- title:
--   P2 M Global Theory Fun Obj Comparison  given Datum theta coord 9af88b4966ba: P2 M Global Theory Fun Obj Comparison  given Datum theta coord 9af88b4966ba
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  given Datum theta coord 9af88b4966ba construction uses the P2 M Global Theory Fun Obj Comparison  given Datum theta coord 9af88b4966ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L596-L604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L596-L604

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem P2M_GlobalTheory_FunObj_Comparison__givenDatum_theta_coord_9af88b4966ba {G : GridData L sc} (B : Frames G) (t : T) (w : Pl D.host.E) (Φ : G.Datum) {j : ℕ}
    (hj : j < D.R.m) (ha : (G.V (.grid 0 j)).rank = D.R.r + j * D.R.t)
    (hb : (G.V (.grid 0 (j + 1))).rank = D.R.r + (j + 1) * D.R.t)
    (x : Matrix (Fin (G.V (.grid 0 (j + 1))).rank) (Fin (G.V (.grid 0 j)).rank) (EAf D)) :
    givenDatum t w B Φ (.theta 0 j) (B.coord t w (X := (0, j + 1)) (Y := (0, j)) ⟨Nat.zero_le _, hj⟩ ⟨Nat.zero_le _, hj.le⟩
      (x.map (cpt (D := D) w))) = stepFn L t w j (((fr (B.β 0 (j + 1)) (B.β 0 j) x).map (cpt (D := D) w)).submatrix
        (ixOf G t w hb) (ixOf G t w ha)) := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«givenDatum_theta_coord» := P2M_GlobalTheory_FunObj_Comparison__givenDatum_theta_coord_9af88b4966ba
