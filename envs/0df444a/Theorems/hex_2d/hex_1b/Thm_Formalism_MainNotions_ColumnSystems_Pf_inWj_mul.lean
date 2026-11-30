-- Prove2me | Theorems.hex_2d.hex_1b.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_mul
-- name    : Formalism.MainNotions.ColumnSystems.Pf.inWj_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:07:17.368875+00:00
-- url     : https://prove2.me/theorems/2d1b5099-95ed-5e67-89ac-3477331f56c4
-- title:
--   Pf: in Wj mul
-- statement:
--   The Pf construction uses the in Wj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/HookKeyOrderGeOne.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/HookKeyOrderGeOne.lean#L14-L25

import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_d7.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_HookKeyOrderGeOne
import Theorems.hex_eb.hex_94.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_mul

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

theorem Formalism.MainNotions.ColumnSystems.Pf.inWj_mul {w : O} {P Q : MvPolynomial σ (KK O)} {a b : ℕ} (hP : InWj w P a) (hQ : InWj w Q b) :
    InWj w (P * Q) (a + b) := by sorry
