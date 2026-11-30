-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.root_finOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:40:31.383566+00:00
-- url     : https://prove2.me/submissions/f45ba7a3-62bf-4aba-bf7e-1eb778ead770

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_d9.hex_09.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_bigM_pos
import Theorems.hex_e4.hex_10.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_root_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable {g : ℕ} [Fact g.Prime]
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution {N : ℕ} {f : (ZMod g)[X]} (h0 : f.coeff 0 ≠ 0) (hd : f.natDegree = N)
    {x : Formalism.CyclotomicNorms.Fbar g} (hx : x ∈ Formalism.CyclotomicNorms.rootsBar f) : IsOfFinOrder x :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨bigM g N, bigM_pos (Fact.out : g.Prime).two_le N, root_pow h0 hd hx⟩
end Formalism.MainNotions.N.PlaceLabelTeichmuller
