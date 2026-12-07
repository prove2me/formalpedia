-- Prove2me | Theorems.hex_0f.hex_ba.Thm_PositivityTheory_SiegelWeilFormula_ThetaDictR_PureA_ev_matmul_int
-- name    : PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA.ev_matmul_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:33.01112+00:00
-- url     : https://prove2.me/theorems/0fba9e9e-5bc0-5e55-936e-b9b39b259b38
-- title:
--   Pure A: ev matmul int
-- statement:
--   The Pure A construction uses the ev matmul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/BasisReprMap.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/BasisReprMap.lean#L91-L101

import Definitions.hex_92.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_RelReal
import Definitions.hex_93.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_BasisReprMap
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA.ev_matmul_int (bs : Module.Basis (Fin 2) F E) {q : ℕ} (A : Matrix (Fin q) (Fin q) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E)) :
    ∀ᶠ v in cofinite, ∀ (p : ℕ) (M : Matrix (Fin p) (Fin q) (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)),
      IntM bs v M → IntM bs v (M * A.map (mapV v)) := by sorry
