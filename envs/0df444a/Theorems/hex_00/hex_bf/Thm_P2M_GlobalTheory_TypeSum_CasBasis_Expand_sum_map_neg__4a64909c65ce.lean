-- Prove2me | Theorems.hex_00.hex_bf.Thm_P2M_GlobalTheory_TypeSum_CasBasis_Expand_sum_map_neg__4a64909c65ce
-- name    : P2M_GlobalTheory_TypeSum_CasBasis_Expand_sum_map_neg__4a64909c65ce
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:46.951596+00:00
-- url     : https://prove2.me/theorems/00bf0b7b-d62d-5b4a-95fa-b4b0fa5876d4
-- title:
--   P2 M Global Theory Type Sum Cas Basis Expand sum map neg  4a64909c65ce: P2 M Global Theory Type Sum Cas Basis Expand sum map neg  4a64909c65ce
-- statement:
--   The P2 M Global Theory Type Sum Cas Basis Expand sum map neg  4a64909c65ce construction uses the P2 M Global Theory Type Sum Cas Basis Expand sum map neg  4a64909c65ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignatureLieSetExpandOrthonormalBases.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignatureLieSetExpandOrthonormalBases.lean#L35-L39

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
import Definitions.hex_d4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignatureLieSetExpandOrthonormalBases
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.Expand
variable {n : ℕ}

theorem P2M_GlobalTheory_TypeSum_CasBasis_Expand_sum_map_neg__4a64909c65ce {α M : Type*} [AddCommGroup M] (l : List α) (f : α → M) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by sorry

alias «GlobalTheory».«TypeSum».«CasBasis».«Expand».«sum_map_neg'» := P2M_GlobalTheory_TypeSum_CasBasis_Expand_sum_map_neg__4a64909c65ce
