-- Prove2me | solution 1 for GlobalTheory.CuspStabFin.isCuspForm_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T13:49:18.884906+00:00
-- url     : https://prove2.me/submissions/15e03049-eefb-4fbc-a9ab-d56beb274454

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
import Theorems.hex_97.hex_18.Thm_P2M_GlobalTheory_CuspStabFin_isCuspForm_act__3cc2086f1ef1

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
namespace GlobalTheory.CuspStabFin
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (E : Type) [Field E] [NumberField E]
    [IsTotallyComplex E] (a : ℕ) (o : GlobalTheory.CuspRep.Op E a) (φ : GlobalTheory.CuspRep.Sm E a),
    GlobalTheory.CuspRep.IsCuspForm φ → GlobalTheory.CuspRep.IsCuspForm (GlobalTheory.CuspRep.act o φ) :=
  fun hP _ _ _ _ _ o φ h => GlobalTheory.CuspStabFin.isCuspForm_act' hP o φ h
end GlobalTheory.CuspStabFin
