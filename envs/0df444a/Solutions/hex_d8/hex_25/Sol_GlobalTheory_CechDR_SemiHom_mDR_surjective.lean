-- Prove2me | solution 1 for GlobalTheory.CechDR.SemiHom.mDR_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:48:33.445515+00:00
-- url     : https://prove2.me/submissions/02f811d7-f831-405c-8e0d-f787b9b6f8d6

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_09.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamAlgebraQuotientRingSurjectiveAndKernel
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechDR
variable {R B G : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing G] [Algebra R G]
  {q : B →+* G} (h : SemiHom (RingHom.id R) q)
namespace GlobalTheory.CechDR
namespace SemiHom
theorem _root_.solution (hq : Function.Surjective q) : Function.Surjective h.mDR := by
  intro x
  induction x using indDR with
  | h g =>
    obtain ⟨b, rfl⟩ := hq g
    exact ⟨_, h.mDR_algebraMap b⟩
  | hd g =>
    obtain ⟨b, rfl⟩ := hq g
    exact ⟨ι1 (D R B b), by rw [h.mDR_ι, h.m1_D]⟩
  | hm x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩
  | ha x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
end SemiHom
end GlobalTheory.CechDR
