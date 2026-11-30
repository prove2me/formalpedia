-- Prove2me | Theorems.hex_26.hex_72.Thm_Formalism_MainNotions_SelectionLemmas_Pf_vsDeg_eq
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.vsDeg_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:59:37.567066+00:00
-- url     : https://prove2.me/theorems/267207af-32cf-51ae-bb72-a46fb701d312
-- title:
--   Pf: vs Deg eq
-- statement:
--   The Pf construction uses the vs Deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L132-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L132-L139

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.vsDeg_eq (m : Fin n' × Fin (r + K) →₀ ℕ) : vsDeg m = Finsupp.linearCombination ℕ wtVS m := by sorry
