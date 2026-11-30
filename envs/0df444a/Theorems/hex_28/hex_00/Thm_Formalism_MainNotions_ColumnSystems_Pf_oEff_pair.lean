-- Prove2me | Theorems.hex_28.hex_00.Thm_Formalism_MainNotions_ColumnSystems_Pf_oEff_pair
-- name    : Formalism.MainNotions.ColumnSystems.Pf.oEff_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:02.556147+00:00
-- url     : https://prove2.me/theorems/28003079-1389-5ee6-aba7-0840b31d424e
-- title:
--   Pf: o Eff pair
-- statement:
--   The Pf construction uses the o Eff pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L373-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L373-L383

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.oEff_pair {s r : ℕ} (S : SegData s) (rz ry : Fin s → Fin (r + 1) → ℕ) {A : ℕ} {Ai Ci : Fin s → ℕ}
    {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} (lam : Fin r → ℤ) (jp : ℕ) (h : IsChain (kLetters A Ai Ci) mu) (i : Fin s) :
    (oEff S (pairBlock S rz ry Ai mu lam jp) i : ℤ) = pairO mu Ai i := by sorry
