-- Prove2me | Theorems.hex_2a.hex_31.Thm_GlobalTheory_Published_SiegelModel_conjInv_iff
-- name    : GlobalTheory.Published.SiegelModel.conjInv_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:58:47.667588+00:00
-- url     : https://prove2.me/theorems/2a31e2e5-ae3c-506f-bf61-8979936d4975
-- title:
--   Siegel Model: conj Inv iff
-- statement:
--   The Siegel Model construction uses the conj Inv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConjInvIff.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConjInvIff.lean#L14-L14

import Mathlib
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelModel
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
omit [NumberField K]

theorem GlobalTheory.Published.SiegelModel.conjInv_iff (h : HermFam K (Fin m → K)) : ConjInv h ↔ h.IsConjInv := by sorry
