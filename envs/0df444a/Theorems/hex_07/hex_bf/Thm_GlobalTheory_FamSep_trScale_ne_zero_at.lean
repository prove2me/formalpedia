-- Prove2me | Theorems.hex_07.hex_bf.Thm_GlobalTheory_FamSep_trScale_ne_zero_at
-- name    : GlobalTheory.FamSep.trScale_ne_zero_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:50:35.175655+00:00
-- url     : https://prove2.me/theorems/07bfa5ff-d533-57d0-9e22-ccb0d43c42cb
-- title:
--   Fam Sep: tr Scale ne zero at
-- statement:
--   The Fam Sep construction uses the tr Scale ne zero at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrScaleNeZeroAt.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrScaleNeZeroAt.lean#L16-L17

import Mathlib
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrScaleNeZeroAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.FamSep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
  {m : ℕ} (A : FamIn K G Pl0 T m)

theorem GlobalTheory.FamSep.trScale_ne_zero_at {P : Pl0} (hq : A.q P ≠ 0) : trScale A.r m A.t A.q A.etaVal P ≠ 0 := by sorry
