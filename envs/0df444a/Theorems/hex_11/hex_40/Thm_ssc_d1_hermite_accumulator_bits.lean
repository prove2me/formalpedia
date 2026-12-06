-- Prove2me | Theorems.hex_11.hex_40.Thm_ssc_d1_hermite_accumulator_bits
-- name    : ssc_d1_hermite_accumulator_bits
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:18.15333+00:00
-- url     : https://prove2.me/theorems/1140cc95-a845-50b7-802c-c42e8f5b6165
-- title:
--   Polynomial bit bounds for every partial sum used by the Hermite recovery
-- statement:
--   For any subset of the grid terms, including every prefix in any traversal, both the reduced denominator and the absolute numerator are bounded by powers of two with polynomial exponents in the grid size and precision. The indicated full sum gives the actual output residue.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, Hermite work-tape bounds. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b0.hex_c7.Def_SscRecoveryTerms

theorem ssc_d1_hermite_accumulator_bits {a : ℕ} (b : Ssc.D1.Grid a) (u M p : ℕ)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    let h := (3*M+u-1)/u
    let K := h*u
    let N := 2^(a+1)
    let L := N*K
    let V := p+8*h*2^a+8*M*(a+1)
    let d := (a+1)*N*(L+L*K+K)
    let B := d+(a+1)+K+(a+1)*L+K+V+(2+(a+2)*L)*K
    let sumFor := fun A : Finset (Ssc.D1.Grid a × Fin K) =>
      A.sum (fun x => Ssc.D1.RationalJet.gridTerm b u M p data x.1 x.2.val)
    (∀ A, (sumFor A).den≤2^d ∧ (sumFor A).num.natAbs≤2^B) ∧
      Ssc.D1.RationalJet.recover u M p (Ssc.D1.centeredGridRep b) data =
        Ssc.D1.rationalResidue p (sumFor (Ssc.D1.RationalJet.activeTerms u h)) := by sorry
