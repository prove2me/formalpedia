-- Prove2me | solution 1 for GlobalTheory.BplusDescent.Glue.eventually_clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:33:44.478542+00:00
-- url     : https://prove2.me/submissions/0a794597-0eaa-4dd2-a9f1-bb134ceec0b8

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsTop
import Definitions.hex_a5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSplittingGluesOnCover
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent
open GlobalTheory GlobalTheory.BplusDescent GlobalTheory.BplusDescent.Glue
variable {R R' K : Type} [CommRing R] [CommRing R'] [CommRing K]
namespace GlobalTheory.BplusDescent.Glue
theorem _root_.solution (ι : R →+* K) (a : R) (y : K) (hy : ∃ (N : ℕ) (r : R), ι r = ι a ^ N * y) :
    ∀ᶠ N in Filter.atTop, ∃ r : R, ι r = ι a ^ N * y := by
  obtain ⟨N, r, hr⟩ := hy
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  exact ⟨a ^ d * r, by rw [map_mul, map_pow, hr]; ring⟩
end GlobalTheory.BplusDescent.Glue
