-- Prove2me | Theorems.hex_30.hex_ce.Thm_LateralTheory_DivDb_StructPf_Struct_of
-- name    : LateralTheory.DivDb.StructPf.Struct_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:40.186538+00:00
-- url     : https://prove2.me/theorems/30cec8ac-fd66-5502-9ec3-577565fd7390
-- title:
--   Struct Pf: Struct of
-- statement:
--   The Struct Pf construction uses the Struct of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/StructPf.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/StructPf.lean#L13-L33

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_7e.Def_Development_EtaleCohomology_DivisorCycles_StructPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.StructPf
open LateralTheory.DivDb

theorem LateralTheory.DivDb.StructPf.Struct_of (hTanDeg : TanDeg) (hProj : Proj) (hTanLie : TanLie) (hGrade : Grade)
    (hDiag : DiagScalar) (hAlg : AlgStruct) (hEnv : EnvStab) (hSemis : Semis) : Struct := by sorry
