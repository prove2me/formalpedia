-- Prove2me | solution 1 for OptDQI.lemma_E_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T14:02:11.983522+00:00
-- url     : https://prove2.me/submissions/9269e172-99d3-4074-a1fb-2652420cde09

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

lemma affine_ncard (k d : ℕ) (A : AffineSubspace (ZMod 2) (V k)) (hA : (A : Set (V k)).Nonempty)
    (hdim : Module.finrank (ZMod 2) A.direction = d) : (A : Set (V k)).ncard = 2 ^ d := by
  classical
  obtain ⟨p, hp⟩ := hA
  have h := AffineSubspace.coe_direction_eq_vsub_set_right hp
  have h1 : ((A.direction : Set (V k))).ncard = (A : Set (V k)).ncard := by
    rw [h, Set.ncard_image_of_injective _ (vsub_left_injective p)]
  rw [← h1, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdim]

theorem e1b_main (k d : ℕ) (_hk : 1 ≤ k) (A : AffineSubspace (ZMod 2) (V k))
    (hA : (A : Set (V k)).Nonempty) (hdim : Module.finrank (ZMod 2) A.direction = d) :
    ((A : Set (V k)) ∩ Rset k).ncard ≤ 2 ^ d ∧ ((A : Set (V k)) ∩ Sset k).ncard ≤ 2 ^ d := by
  rw [← affine_ncard k d A hA hdim]
  exact ⟨Set.ncard_inter_le_ncard_left _ _ (Set.toFinite _),
    Set.ncard_inter_le_ncard_left _ _ (Set.toFinite _)⟩

end OptDQI

theorem solution (k d : ℕ) (hk : 1 ≤ k) (A : AffineSubspace (ZMod 2) (OptDQI.V k))
    (hA : (A : Set (OptDQI.V k)).Nonempty) (hdim : Module.finrank (ZMod 2) A.direction = d) :
    ((A : Set (OptDQI.V k)) ∩ OptDQI.Rset k).ncard ≤ 2 ^ d ∧
      ((A : Set (OptDQI.V k)) ∩ OptDQI.Sset k).ncard ≤ 2 ^ d :=
  OptDQI.e1b_main k d hk A hA hdim
