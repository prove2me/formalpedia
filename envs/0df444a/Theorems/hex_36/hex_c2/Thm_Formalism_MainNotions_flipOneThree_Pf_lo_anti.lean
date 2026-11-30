-- Prove2me | Theorems.hex_36.hex_c2.Thm_Formalism_MainNotions_flipOneThree_Pf_lo_anti
-- name    : Formalism.MainNotions.flipOneThree.Pf.lo_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:11:30.114453+00:00
-- url     : https://prove2.me/theorems/36c22f50-4da5-50cc-a229-e8f04a8eae34
-- title:
--   Pf: lo anti
-- statement:
--   The Pf construction uses the lo anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L77-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L77-L110

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_ff.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LastNeZero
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.lo_anti (m : ℕ) (hm : 1 ≤ m) (ccl P Q : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (h0 : lam 0 = (P : ℤ) + ccl) (hl : lam (Fin.last m) = -((Q : ℤ) + ccl))
    (hmid : ∀ i : Fin (m + 1), 0 < i.val → i.val < m → |lam i| ≤ ccl) : Antitone (lam - wtPQ m P Q) := by sorry
