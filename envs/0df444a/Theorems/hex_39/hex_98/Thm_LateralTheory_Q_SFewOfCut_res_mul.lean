-- Prove2me | Theorems.hex_39.hex_98.Thm_LateralTheory_Q_SFewOfCut_res_mul
-- name    : LateralTheory.Q.SFewOfCut.res_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:41:51.647761+00:00
-- url     : https://prove2.me/theorems/399862ae-ebe8-54db-9e49-0131460cfb19
-- title:
--   SFew Of Cut: res mul
-- statement:
--   The SFew Of Cut construction uses the res mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L125-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L125-L132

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
variable {F : Type} [Field F] {k : Type} [Field k] {r : 𝓞 F →+* k}

theorem LateralTheory.Q.SFewOfCut.res_mul {α β : Fˣ} {u w : kˣ} (h : Res r α u) (h' : Res r β w) : Res r (α * β) (u * w) := by sorry
