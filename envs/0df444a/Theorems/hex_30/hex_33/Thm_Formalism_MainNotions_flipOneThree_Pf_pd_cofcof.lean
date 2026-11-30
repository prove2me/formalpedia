-- Prove2me | Theorems.hex_30.hex_33.Thm_Formalism_MainNotions_flipOneThree_Pf_pd_cofcof
-- name    : Formalism.MainNotions.flipOneThree.Pf.pd_cofcof
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:11:56.480709+00:00
-- url     : https://prove2.me/theorems/303394ca-6663-5da6-8cfe-38afb1b1ade4
-- title:
--   Pf: pd cofcof
-- statement:
--   The Pf construction uses the pd cofcof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L110-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L110-L126

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_4f.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
variable (A : Type) [CommRing A] (r : ℕ)

theorem Formalism.MainNotions.flipOneThree.Pf.pd_cofcof (d : ℕ) (g : MvPolynomial (Fin r × Fin r) A) (hg : g.IsHomogeneous d) :
    detY A r ^ d * cofY A r (cofY A r g) = ((pdW A r).det * detY A r ^ (r - 1)) ^ d * g := by sorry
