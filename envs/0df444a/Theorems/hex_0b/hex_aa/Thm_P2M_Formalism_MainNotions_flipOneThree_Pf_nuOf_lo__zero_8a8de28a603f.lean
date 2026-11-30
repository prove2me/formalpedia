-- Prove2me | Theorems.hex_0b.hex_aa.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_nuOf_lo__zero_8a8de28a603f
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_nuOf_lo__zero_8a8de28a603f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:04:06.038072+00:00
-- url     : https://prove2.me/theorems/0baa6cdf-accf-52a2-be43-673c621acef3
-- title:
--   P2 M Formalism Main Notions flip One Three Pf nu Of lo  zero 8a8de28a603f: P2 M Formalism Main Notions flip One Three Pf nu Of lo  zero 8a8de28a603f
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf nu Of lo  zero 8a8de28a603f construction uses the P2 M Formalism Main Notions flip One Three Pf nu Of lo  zero 8a8de28a603f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L139-L142

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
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
variable (mm ccl P Q : ℕ) (lam : Fin (mm + 1 + 1) → ℤ) (h0 : lam 0 = (P : ℤ) + ccl)
  (hl : lam (Fin.last (mm + 1)) = -((Q : ℤ) + ccl))
  (hmid : ∀ i : Fin (mm + 1 + 1), 0 < i.val → i.val < mm + 1 → |lam i| ≤ ccl)
include h0 hl

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_nuOf_lo__zero_8a8de28a603f : nuOf (_root_.Formalism.MainNotions.flipOneThree.Pf.dualWt (lam - wtPQ (mm + 1) P Q)) 0 = 2 * ccl := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«nuOf_lo'_zero» := P2M_Formalism_MainNotions_flipOneThree_Pf_nuOf_lo__zero_8a8de28a603f
