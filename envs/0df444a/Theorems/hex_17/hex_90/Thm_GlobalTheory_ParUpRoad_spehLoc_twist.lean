-- Prove2me | Theorems.hex_17.hex_90.Thm_GlobalTheory_ParUpRoad_spehLoc_twist
-- name    : GlobalTheory.ParUpRoad.spehLoc_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:09:19.067213+00:00
-- url     : https://prove2.me/theorems/17901b95-95f7-41d2-a7bc-5216565e5f00
-- title:
--   Par Up Road: speh Loc twist
-- statement:
--   The Par Up Road construction uses the speh Loc twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsoLocAppendSingleton.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsoLocAppendSingleton.lean#L14-L24

import Mathlib
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_de.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaEigenspaceImage
import Definitions.hex_95.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftOfEachRow
import Definitions.hex_af.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoLocAppendSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParUpRoad
open Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.ThetaExh GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceImage GlobalTheory.IndefiniteRowSideFullHecke.ThetaLiftOfEachComponent
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.ParUpRoad.spehLoc_twist (hL : ParamLaws N A) (p : Part A.CG) (χ : A.CG 1) (w : PlE H) :
    spehLoc N A ⟨p.a, A.tw p.π χ, p.d⟩ w = A.lpChar (spehLoc N A p w) (A.locG χ w) := by sorry
