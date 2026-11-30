-- Prove2me | Theorems.hex_1e.hex_69.Thm_P2M_Formalism_L2_SG_Pf_iUnfold_holds_of__792b6dc74db2
-- name    : P2M_Formalism_L2_SG_Pf_iUnfold_holds_of__792b6dc74db2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:24:37.085025+00:00
-- url     : https://prove2.me/theorems/1e690676-d934-50f7-9529-8101d5d363ba
-- title:
--   P2 M Formalism L2 SG Pf i Unfold holds of  792b6dc74db2: P2 M Formalism L2 SG Pf i Unfold holds of  792b6dc74db2
-- statement:
--   The P2 M Formalism L2 SG Pf i Unfold holds of  792b6dc74db2 construction uses the P2 M Formalism L2 SG Pf i Unfold holds of  792b6dc74db2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/IUnfold.lean#L679-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/IUnfold.lean#L679-L681

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_iUnfold_holds_of__792b6dc74db2 (hK : X.LevelSubgroupCharacter) (hSC : SCompact X u) (hPU : PsiUnit X u) (hCB : ColBound X u hK)
    (hSec : SinfSection X u) : Cut.IUnfold X u hK := by sorry

alias «Formalism».«L2».«SG».«Pf».«iUnfold_holds_of'» := P2M_Formalism_L2_SG_Pf_iUnfold_holds_of__792b6dc74db2
