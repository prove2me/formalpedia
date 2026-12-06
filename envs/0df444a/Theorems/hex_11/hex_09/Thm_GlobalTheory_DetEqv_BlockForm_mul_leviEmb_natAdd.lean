-- Prove2me | Theorems.hex_11.hex_09.Thm_GlobalTheory_DetEqv_BlockForm_mul_leviEmb_natAdd
-- name    : GlobalTheory.DetEqv.BlockForm.mul_leviEmb_natAdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:59:37.196102+00:00
-- url     : https://prove2.me/theorems/1109126f-ecfc-5eda-99ae-be972e33121f
-- title:
--   Block Form: mul levi Emb nat Add
-- statement:
--   The Block Form construction uses the mul levi Emb nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L71-L82

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm
variable {k : Type} [Field k] [TopologicalSpace k]
omit [TopologicalSpace k]

theorem GlobalTheory.DetEqv.BlockForm.mul_leviEmb_natAdd (n x m : ℕ) (X : Matrix (Fin n) (Fin (x + m)) k) (g : GL (Fin (![x, m] 1)) k)
    (i : Fin n) (j : Fin m) :
    (X * ((leviEmb k (GlobalTheory.ThK.MidJac.e2 x m) (Pi.mulSingle (1 : Fin 2) g) :
      GL (Fin (x + m)) k) : Matrix (Fin (x + m)) (Fin (x + m)) k)) i (Fin.natAdd x j) =
      ∑ l : Fin m, X i (Fin.natAdd x l) * g.val l j := by sorry
