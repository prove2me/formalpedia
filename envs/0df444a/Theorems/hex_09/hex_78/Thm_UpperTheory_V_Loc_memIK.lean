-- Prove2me | Theorems.hex_09.hex_78.Thm_UpperTheory_V_Loc_memIK
-- name    : UpperTheory.V.Loc.memIK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:57:33.003455+00:00
-- url     : https://prove2.me/theorems/097842c6-e997-50cf-9cc0-388cfbcdc48e
-- title:
--   Loc: mem IK
-- statement:
--   The Loc construction uses the mem IK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemIK.lean#L5-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemIK.lean#L5-L16

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_c9.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemIK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology

theorem UpperTheory.V.Loc.memIK :
    ∀ {v : ℕ} [Fact v.Prime] (K : FinExt v) (g : ↥(GK K)), g ∈ IK K ↔ (g : GQ v) ∈ Iq v := by sorry
