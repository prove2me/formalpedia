-- Prove2me | Theorems.hex_0f.hex_b0.Thm_LateralTheory_Q_SFewOfCut_not_dvd_pow_sub_one
-- name    : LateralTheory.Q.SFewOfCut.not_dvd_pow_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:41:57.318444+00:00
-- url     : https://prove2.me/theorems/0fb08628-f343-577b-b13a-7b0d845902d9
-- title:
--   SFew Of Cut: not dvd pow sub one
-- statement:
--   The SFew Of Cut construction uses the not dvd pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L16-L31

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SFewOfCut

theorem LateralTheory.Q.SFewOfCut.not_dvd_pow_sub_one (l c M d : ℕ) (hl : l.Prime) (hM : M < l ^ c) (hd0 : 0 < d) (hd : d < M) :
    ¬ (l : ℤ) ^ (c + M) ∣ (1 + (l : ℤ) ^ c) ^ d - 1 := by sorry
