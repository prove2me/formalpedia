-- Prove2me | Theorems.hex_3c.hex_01.Thm_Formalism_MainNotions_PlaneGram_brRen_ddiv
-- name    : Formalism.MainNotions.PlaneGram.brRen_ddiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:01.973232+00:00
-- url     : https://prove2.me/theorems/3c01f98c-1082-5d76-bc15-ac98d1138e53
-- title:
--   Plane Gram: br Ren ddiv
-- statement:
--   The Plane Gram construction uses the br Ren ddiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L55-L59

import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Definitions.hex_41.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrRenExpandMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable {K : Type} [Field K] {r : ℕ}

theorem Formalism.MainNotions.PlaneGram.brRen_ddiv (M α : Fin r →₀ ℕ) :
    brRen K r (ddiv M (monomial α (1 : K))) =
      divDer (atLetter () (fun a => M a)) (monoL (K := K) (fun a => α a)) := by sorry
