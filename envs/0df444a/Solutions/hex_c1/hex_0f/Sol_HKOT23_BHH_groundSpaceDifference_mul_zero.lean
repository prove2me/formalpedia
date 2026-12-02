-- Prove2me | solution 1 for HKOT23.BHH.groundSpaceDifference_mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:25.360159+00:00
-- url     : https://prove2.me/submissions/e5bd1638-c308-4a45-8207-56a2e0e1da8b

import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (G : ℕ → E →L[ℂ] E)
    (hnest : ∀ i j,i ≤ j → G i*G j=G j ∧ G j*G i=G j)
    (i j : ℕ) (hij : i ≠ j) :
    HKOT23.BHH.groundSpaceDifference G i*HKOT23.BHH.groundSpaceDifference G j=0 := by
  unfold HKOT23.BHH.groundSpaceDifference
  rcases lt_or_gt_of_ne hij with hij | hji
  · have h00 := (hnest i j (by omega)).1
    have h01 := (hnest i (j+1) (by omega)).1
    have h10 := (hnest (i+1) j (by omega)).1
    have h11 := (hnest (i+1) (j+1) (by omega)).1
    rw [sub_mul,mul_sub,mul_sub,h00,h01,h10,h11,sub_self]
  · have h00 := (hnest j i (by omega)).2
    have h01 := (hnest (j+1) i (by omega)).2
    have h10 := (hnest j (i+1) (by omega)).2
    have h11 := (hnest (j+1) (i+1) (by omega)).2
    rw [sub_mul,mul_sub,mul_sub,h00,h01,h10,h11]
    abel
