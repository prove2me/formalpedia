-- Prove2me | Theorems.hex_41.hex_13.Thm_GlobalTheory_CuspStabFin_zalg_comm_fin
-- name    : GlobalTheory.CuspStabFin.zalg_comm_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:12:04.289149+00:00
-- url     : https://prove2.me/theorems/41133723-3639-53fa-bc17-90fba00c9b24
-- title:
--   Cusp Stab Fin: zalg comm fin
-- statement:
--   The Cusp Stab Fin construction uses the zalg comm fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspFormOperatorAct.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspFormOperatorAct.lean#L27-L43

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_69.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteCompactRepStatement
import Definitions.hex_83.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteLieActionStatement
import Definitions.hex_7e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCompactOrbitLieDerivativeStatement
import Definitions.hex_fd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGrowthOfFinite
import Definitions.hex_6d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspFormStatement
import Definitions.hex_01.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspFormOperatorAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.CuspStabFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspStabFin.zalg_comm_fin (k : GL (Fin a) (Af E)) {z : Module.End ℂ (Sm E a)} (hz : z ∈ Zalg E a) :
    z * finRep E a k = finRep E a k * z := by sorry
