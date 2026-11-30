-- Prove2me | Theorems.hex_3c.hex_76.Thm_Formalism_MainNotions_ThetaNormsAndLinks_vAdd_nonneg_int
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.vAdd_nonneg_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:01:59.445984+00:00
-- url     : https://prove2.me/theorems/3c76b939-f0c8-5972-9660-5f126219cccc
-- title:
--   Theta Norms And Links: v Add nonneg int
-- statement:
--   The Theta Norms And Links construction uses the v Add nonneg int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L622-L630
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L622-L630

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM

theorem Formalism.MainNotions.ThetaNormsAndLinks.vAdd_nonneg_int {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    0 ≤ vAdd la (a : K) := by sorry
