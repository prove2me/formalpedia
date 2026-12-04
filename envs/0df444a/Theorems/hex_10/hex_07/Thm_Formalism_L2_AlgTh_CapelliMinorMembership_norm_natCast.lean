-- Prove2me | Theorems.hex_10.hex_07.Thm_Formalism_L2_AlgTh_CapelliMinorMembership_norm_natCast
-- name    : Formalism.L2.AlgTh.CapelliMinorMembership.norm_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:37.597151+00:00
-- url     : https://prove2.me/theorems/10073d0a-8544-5699-8156-651d1971c9e8
-- title:
--   Capelli Minor Membership: norm nat Cast
-- statement:
--   The Capelli Minor Membership construction uses the norm nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EigenFrameDualOf.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EigenFrameDualOf.lean#L16-L23

import Definitions.hex_75.hex_d5.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementEig
import Definitions.hex_89.hex_60.Def_ReciprocityTheory_EigenFrames_EigenSt
import Definitions.hex_4f.hex_47.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EigenFrameDualOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.GD (InMul frameM)
open Formalism.L2.Col (Fields Sp)
open Formalism.L2.Ker (Amb DVar)
open Formalism.L2.AlgTh.CapelliMinorMembership

theorem Formalism.L2.AlgTh.CapelliMinorMembership.norm_natCast (p : ℕ) [Fact p.Prime] {N : ℕ} (h : ¬ p ∣ N) : ‖(N : ℂ_[p])‖ = 1 := by sorry
