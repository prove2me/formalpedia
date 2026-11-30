-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.gysinTwistZero_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:23.97722+00:00
-- url     : https://prove2.me/submissions/e9c11a2a-1de9-4816-afb3-7496a0f9c557

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_7c.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_GysinTwistZeroExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
open scoped TensorProduct DirectSum
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution : GysinCondition := by
  intro hI hB l _ k _ _ hl hT hG
  obtain ⟨GT⟩ := hG
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  choose u v huv using hT
  have hu : ∀ j : ℕ, IsUnit (((l ^ j : ℕ)) : k) := by
    intro j
    rw [Nat.cast_pow]
    exact (isUnit_iff_ne_zero.mpr hl).pow j
  refine ⟨mkGys0 hI GT hu (fun i j => (v i).1 j) (fun i j => (v i).2 j) ?_⟩
  intro i j X p n
  exact (hB hI k (l ^ j) (hu j) i ((u i).1 j) ((v i).1 j) (huv i j) p n 0 (-i)).1 (add_zero (-i))
end UpperTheory.Gal.KunnethLefschetz
