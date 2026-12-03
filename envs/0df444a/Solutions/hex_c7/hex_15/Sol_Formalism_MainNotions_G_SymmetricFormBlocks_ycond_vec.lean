-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.ycond_vec
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:24:29.456342+00:00
-- url     : https://prove2.me/submissions/0f1ca7aa-28a9-4a4e-a41c-9c3b5864b63e

import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_8c.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegSubSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM Formalism.GM.M
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}
variable [NeZero r]

theorem solution (LL LL' : M.Letters N) (h : LL.vec = LL'.vec) (J : ℕ) (Mt : WithTop ℤ) :
    M.YCond p (r := r) LL J Mt = M.YCond p (r := r) LL' J Mt := by
  obtain ⟨v, d⟩ := LL
  obtain ⟨v', d'⟩ := LL'
  simp only at h
  subst h
  rfl
