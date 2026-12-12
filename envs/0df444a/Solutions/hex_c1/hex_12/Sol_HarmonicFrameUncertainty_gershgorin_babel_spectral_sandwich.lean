-- Prove2me | solution 1 for HarmonicFrameUncertainty.gershgorin_babel_spectral_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:46:34.538069+00:00
-- url     : https://prove2.me/submissions/04706e32-d26a-4004-b426-a4c785e965cc

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_1d.hex_9e.Thm_HarmonicFrameUncertainty_finSumNat_le_of_pointwise
import Theorems.hex_00.hex_3d.Thm_HarmonicFrameUncertainty_finSumNat_mul_right
import Theorems.hex_f8.hex_4f.Thm_HarmonicFrameUncertainty_finSum_extract_diag
import Theorems.hex_a2.hex_1f.Thm_HarmonicFrameUncertainty_finSum_natAbs_le

open HarmonicFrameUncertainty

theorem solution (n : Nat)
    (G : Fin n -> Fin n -> Int) (v : Fin n -> Int) (D lam : Int) (j0 : Fin n)
    (hdiag : G j0 j0 = D)
    (heig : finSum n (fun j => G j0 j * v j) = lam * v j0)
    (hmax : ∀ j : Fin n, (v j).natAbs ≤ (v j0).natAbs)
    (hnz : 0 < (v j0).natAbs) :
    (lam - D).natAbs ≤ finSumNat n (fun j => if j = j0 then 0 else (G j0 j).natAbs) := by
  have hextr := finSum_extract_diag n j0 (fun j => G j0 j * v j)
  rw [hdiag, heig] at hextr
  have hdiff : (lam - D) * v j0 = finSum n (fun j => if j = j0 then 0 else G j0 j * v j) := by
    rw [Int.sub_mul]; omega
  have habs : (lam - D).natAbs * (v j0).natAbs ≤
      finSumNat n (fun j => if j = j0 then 0 else (G j0 j).natAbs) * (v j0).natAbs := by
    calc
      (lam - D).natAbs * (v j0).natAbs
          = ((lam - D) * v j0).natAbs := (Int.natAbs_mul (lam - D) (v j0)).symm
      _ = (finSum n (fun j => if j = j0 then 0 else G j0 j * v j)).natAbs := by rw [hdiff]
      _ ≤ finSumNat n (fun j => (if j = j0 then (0 : Int) else G j0 j * v j).natAbs) :=
            finSum_natAbs_le n _
      _ ≤ finSumNat n (fun j => (if j = j0 then 0 else (G j0 j).natAbs) * (v j0).natAbs) := by
            apply finSumNat_le_of_pointwise
            intro j
            by_cases hj : j = j0
            · simp [hj]
            · simp only [hj, ite_false, Int.natAbs_mul]
              exact Nat.mul_le_mul_left (G j0 j).natAbs (hmax j)
      _ = finSumNat n (fun j => if j = j0 then 0 else (G j0 j).natAbs) * (v j0).natAbs :=
            finSumNat_mul_right (v j0).natAbs n _
  exact Nat.le_of_mul_le_mul_right habs hnz
