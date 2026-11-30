-- Prove2me | Theorems.hex_45.hex_f4.Thm_Formalism_MainNotions_Inhab_extension_by_zero_val_eq
-- name    : Formalism.MainNotions.Inhab.extension_by_zero_val_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:56:24.66308+00:00
-- url     : https://prove2.me/theorems/45f437d0-491e-45e9-8667-8a7674c510f7
-- title:
--   Inhab: extension by zero val eq
-- statement:
--   The Inhab construction uses the extension by zero val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L106-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L106-L127

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.extension_by_zero_val_eq {D D' : D7} {P : Prop} (_he : P)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (f : D.host.TT → ℤ) (f' : D'.host.TT → ℤ)
    (hf : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val → f t = f' t')
    (t : G.HH D) (t' : G.HH D') (ht : t.val = t'.val) :
    (if h : t ∈ D.host.TT then f ⟨t, h⟩ else 0) = (if h : t' ∈ D'.host.TT then f' ⟨t', h⟩ else 0) := by sorry
