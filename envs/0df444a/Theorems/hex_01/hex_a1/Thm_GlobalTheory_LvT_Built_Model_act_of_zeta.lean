-- Prove2me | Theorems.hex_01.hex_a1.Thm_GlobalTheory_LvT_Built_Model_act_of_zeta
-- name    : GlobalTheory.LvT.Built.Model.act_of_zeta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:15:15.564157+00:00
-- url     : https://prove2.me/theorems/01a184b9-9a81-5af6-9159-e4c7de881b83
-- title:
--   Model: act of zeta
-- statement:
--   The Model construction uses the act of zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsAboveNe.lean#L182-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsAboveNe.lean#L182-L190

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
variable {D : D7} {u : D.what₂.Word} {B : Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}

theorem GlobalTheory.LvT.Built.Model.act_of_zeta (R : B.Real i sp M) (ζ : CommGroup.torsion (D.what₂.LL)ˣ) (b) (g : (B.I.S i).G b)
    (h1 : (B.I.S i).gam b g = 1) (h2 : (B.I.S i).chr b g = ζ.1) (d) (y : M.Val) :
    R.zeta ζ • R.pt b d = R.hom b g • R.pt b d ∧ M.act (R.zeta ζ) y = M.act (R.hom b g) y := by sorry
