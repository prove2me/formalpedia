-- Prove2me | Theorems.hex_13.hex_62.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_cov_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.ta_cov_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:05:13.864999+00:00
-- url     : https://prove2.me/theorems/136293f6-641b-559a-822f-0b61ff6c4131
-- title:
--   Pf: ta cov of
-- statement:
--   The Pf construction uses the ta cov of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TwoLetterLatticeGaussInverse.lean#L64-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TwoLetterLatticeGaussInverse.lean#L64-L82

import Definitions.hex_4f.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TaIntOfRename
import Definitions.hex_3c.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TwoLetterLatticeGaussInverse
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} (R : RS p n') (m : ℕ) (hm : 1 ≤ m) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) R.Kf) (hg : IsUnit g.det)
include hm hg

theorem Formalism.MainNotions.flipOneThree.Pf.ta_cov_of (Q : ℕ) (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) R.Kf)
    (hF : F ∈ H0 R.O m (letterWt m Q false) (colSpan R.O g)) :
    ∃ b : MvPolynomial (Fin (m + 1)) R.Kf, b.IsHomogeneous Q ∧ ta_Int R.O b ∧
      F = g.det ^ Q • rowAct R.Kf g⁻¹ (aeval (covY R.Kf m) b) := by sorry
