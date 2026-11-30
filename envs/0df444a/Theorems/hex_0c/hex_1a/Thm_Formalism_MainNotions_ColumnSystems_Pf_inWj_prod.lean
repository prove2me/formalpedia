-- Prove2me | Theorems.hex_0c.hex_1a.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_prod
-- name    : Formalism.MainNotions.ColumnSystems.Pf.inWj_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:13:34.664264+00:00
-- url     : https://prove2.me/theorems/0c1a0f7b-7cb6-48a6-b84a-26ae435f53a0
-- title:
--   Pf: in Wj prod
-- statement:
--   The Pf construction uses the in Wj prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/HookKeyOrderGeOne.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/HookKeyOrderGeOne.lean#L42-L49

import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_d7.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_HookKeyOrderGeOne
import Theorems.hex_8d.hex_c3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod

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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.inWj_prod {w : O} {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ (KK O)) (a : ι → ℕ)
    (h : ∀ i ∈ s, InWj w (P i) (a i)) : InWj w (∏ i ∈ s, P i) (∑ i ∈ s, a i) := by sorry
