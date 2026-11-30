-- Prove2me | Theorems.hex_14.hex_21.Thm_Formalism_MainNotions_PlaneGram_brRen_term
-- name    : Formalism.MainNotions.PlaneGram.brRen_term
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:58:10.194583+00:00
-- url     : https://prove2.me/theorems/1421be20-a372-575c-bc25-7ce988f89f18
-- title:
--   Plane Gram: br Ren term
-- statement:
--   The Plane Gram construction uses the br Ren term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L61-L70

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

theorem Formalism.MainNotions.PlaneGram.brRen_term (P : ℕ) (ρ' δ κ β : Fin r →₀ ℕ) (x : K) :
    brRen K r (monomial ρ' x * expand P (monomial δ (1 : K) * ddiv κ (monomial β (1 : K)))) =
      C (x * ∏ a, (((β a).choose (κ a) : ℕ) : K)) * monoL (K := K) (fun a => ρ' a) *
        monoL (K := K) (fun a => P * (β a - κ a + δ a)) := by sorry
