-- Prove2me | solution 1 for ssc_d1_crossing_form
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:42.901531+00:00
-- url     : https://prove2.me/submissions/2abfee49-37c8-4c68-845b-1df97eead71d

import Definitions.hex_30.hex_2c.Def_SscCrossing
import Theorems.hex_b6.hex_5a.Thm_ssc_d1_crossing_row
import Mathlib.Tactic.Ring


theorem solution {R : Type} [CommRing R] (hom : Ssc.D1.dyadicIntegers →+* R)
    {a m : ℕ} (base t : Ssc.D1.Grid a) (different : t≠base) (p : ℕ) (z : R) (precision : (2:R)^(p+1)=0)
    (x y₀ : ℕ) (sameBit : x.testBit (Ssc.D1.gridLevel (t-base)) = y₀.testBit (Ssc.D1.gridLevel (t-base)))
    (j : Fin m → ℕ) (r : Fin m → Ssc.D1.Grid a)
    (tile : ∀ c, ((r c).val:ℤ)=(base.val:ℤ)+y₀-x+2^(Ssc.D1.gridLevel (t-base)+1)*j c) :
    ∃ (quotient : ℕ → R) (W : Fin m → Polynomial Ssc.D1.dyadicIntegers),
      (∀ c, (W c).map Ssc.D1.dyadicIntegers.subtype=Ssc.D1.shiftedWeight base t (r c)) ∧
      ∀ X : Fin m → R, ∑ c, (W c).eval₂ hom z * X c =
        (Finset.range p).sum (fun b => quotient b * (2^(b+1) * ∑ c, (j c:R)^b * X c)) := by
  classical
  obtain ⟨coeff,divides,values⟩ := ssc_d1_crossing_row hom base t different p z precision x y₀ sameBit
  choose quotient hq using divides
  have entries (c : Fin m) := values (j c) (r c) (tile c)
  choose W kernel value using entries
  refine ⟨quotient,W,kernel,?_⟩
  intro X
  simp_rw [value,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [hq b,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring
