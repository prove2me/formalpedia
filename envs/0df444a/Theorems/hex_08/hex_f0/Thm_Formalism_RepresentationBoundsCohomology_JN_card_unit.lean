-- Prove2me | Theorems.hex_08.hex_f0.Thm_Formalism_RepresentationBoundsCohomology_JN_card_unit
-- name    : Formalism.RepresentationBoundsCohomology.JN.card_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:07:43.718826+00:00
-- url     : https://prove2.me/theorems/08f03461-0e0a-5577-9cb0-6d5255e3c1f5
-- title:
--   JN: card unit
-- statement:
--   The JN construction uses the card unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/LiftCaseAHerrSources.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/LiftCaseAHerrSources.lean#L11-L18

import Definitions.hex_f5.hex_cc.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_LiftCaseAHerrSources
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JN.card_unit (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hn : n = ℓ - 1) : IsUnit ((n : ℕ) : ℤ_[ℓ]) := by sorry
