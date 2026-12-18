-- Prove2me | Theorems.hex_1d.hex_ca.Thm_UpperTheory_TNZ_Grp_step_jacFin
-- name    : UpperTheory.TNZ.Grp.step_jacFin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:06:47.430652+00:00
-- url     : https://prove2.me/theorems/1dcac6b3-aa68-5edc-989f-ccf384c116cc
-- title:
--   Grp: step jac Fin
-- statement:
--   The Grp construction uses the step jac Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetFiniteLength2.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetFiniteLength2.lean#L27-L30

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_01.hex_2d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetFiniteLength2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp

theorem UpperTheory.TNZ.Grp.step_jacFin {n : ℕ} (G : Grp k n) : G.JacquetModuleFiniteProp := by sorry
