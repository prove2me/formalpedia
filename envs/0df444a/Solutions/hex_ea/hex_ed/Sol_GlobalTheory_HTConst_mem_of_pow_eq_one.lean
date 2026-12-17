-- Prove2me | solution 1 for GlobalTheory.HTConst.mem_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:10:10.419908+00:00
-- url     : https://prove2.me/submissions/e5181ca1-0d83-41ce-8a58-a74f6ba7459e

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Theorems.hex_1d.hex_b4.Thm_GlobalTheory_ShFam_KeySec_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.HTConst
namespace GlobalTheory.HTConst
theorem _root_.solution {K : Type} [Field K] (W : ValuationSubring K) {z : K} {N : ℕ} (hN : 0 < N) (h : z ^ N = 1) :
    z ∈ W := by
  rcases W.mem_or_inv_mem z with h1 | h1
  · exact h1
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have e : z = (z⁻¹) ^ k := by
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ']; exact h)
    rw [e]
    exact pow_mem h1 _
end GlobalTheory.HTConst
