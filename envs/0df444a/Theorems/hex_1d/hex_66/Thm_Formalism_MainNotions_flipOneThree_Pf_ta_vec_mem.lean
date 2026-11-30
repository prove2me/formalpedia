-- Prove2me | Theorems.hex_1d.hex_66.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_vec_mem
-- name    : Formalism.MainNotions.flipOneThree.Pf.ta_vec_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:05:12.268129+00:00
-- url     : https://prove2.me/theorems/1d664945-0ff0-56f2-b9eb-f89429b1a879
-- title:
--   Pf: ta vec mem
-- statement:
--   The Pf construction uses the ta vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TwoLetterLatticeGaussInverse.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TwoLetterLatticeGaussInverse.lean#L21-L30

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

theorem Formalism.MainNotions.flipOneThree.Pf.ta_vec_mem (P : ℕ) (a : MvPolynomial (Fin (m + 1)) R.Kf) (ha : a.IsHomogeneous P) (hI : ta_Int R.O a) :
    rowAct R.Kf g⁻¹ (rename (fun i => (i, (0 : Fin (m + 1)))) a) ∈ H0 R.O m (letterWt m P true) (colSpan R.O g) := by sorry
