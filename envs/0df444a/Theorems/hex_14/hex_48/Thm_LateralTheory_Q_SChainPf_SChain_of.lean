-- Prove2me | Theorems.hex_14.hex_48.Thm_LateralTheory_Q_SChainPf_SChain_of
-- name    : LateralTheory.Q.SChainPf.SChain_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:31.950182+00:00
-- url     : https://prove2.me/theorems/1448b6e3-76ab-5379-a061-25eeebf347cb
-- title:
--   SChain Pf: SChain of
-- statement:
--   The SChain Pf construction uses the SChain of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L126-L129

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SChainPf
variable {A : Type} [CommRing A]

theorem LateralTheory.Q.SChainPf.SChain_of : UpperTheory.V.ZK.SChain := by sorry
