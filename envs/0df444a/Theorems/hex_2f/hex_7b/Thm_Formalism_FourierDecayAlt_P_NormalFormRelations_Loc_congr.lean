-- Prove2me | Theorems.hex_2f.hex_7b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_Loc_congr
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.Loc.congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:50:34.578758+00:00
-- url     : https://prove2.me/theorems/2f7b1b07-80db-563e-9aa8-340edf0bc353
-- title:
--   Loc: congr
-- statement:
--   The Loc construction uses the congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L176-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L176-L187

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_88.hex_ee.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_MulBy_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.Loc.congr {a : MA.A P (MA.DQ P)} (ha : Loc a) {U : Set (MA.E P.r)} (hU : IsOpen U)
    {f g : M.Ty P → MA.SmQ P.r P.TT} (h : ∀ ρ (q : MA.Qp P.r P.TT), q.1 ∈ U → MA.evQ P (f ρ) q = MA.evQ P (g ρ) q)
    (ρ : M.Ty P) (q : MA.Qp P.r P.TT) (hq : q.1 ∈ U) :
    MA.evQ P (MA.actA P a f ρ) q = MA.evQ P (MA.actA P a g ρ) q := by sorry
