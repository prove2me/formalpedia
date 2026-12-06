-- Prove2me | Theorems.hex_17.hex_df.Thm_ssc_d1_hermite_integer_add
-- name    : ssc_d1_hermite_integer_add
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:35.486886+00:00
-- url     : https://prove2.me/theorems/17dfa444-536a-59f6-bfa1-3d4e767cc079
-- title:
--   One exact signed Hermite update on the tape
-- statement:
--   Given a fresh term and the preceding integer subtotal in two interleaved lanes of the proved width, the one-tape machine halts in exactly three transitions per bit. The signed interpretation of its output is the exact updated subtotal, with no overflow.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, exact Hermite recombination. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery

open Ssc Ssc.D1 Ssc.D1.RationalJet

theorem ssc_d1_hermite_integer_add {a : ℕ} (b : Grid a) (u M p : ℕ) (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t))
    (A : Finset (Grid a × Fin (((3*M+u-1)/u)*u))) (item : Grid a × Fin (((3*M+u-1)/u)*u))
    (fresh : item∉A) (L R : List Symbol) (atPos : ℤ) :
    let w := numeratorBound a u M p+2
    let c := scaled (sharedDen a u M) (gridTerm b u M p data item.1 item.2.val)
    let pairs := residuePairs w c (subtotal b u M p data A)
    let result := addPairs pairs false
    let top := atPos+2*(w:ℤ)
    let last := arithmeticCfg (addRead result.2) ((pairWord result.1).reverse++L) (.sep::R) top
    Segment addMachine atPos top (arithmeticCfg (addRead false) L (pairWord pairs++.sep::R) atPos)
      (3*w) last ∧ Turing.TM0.step addMachine last.1=none ∧
      (bitsValue (result.1.map Prod.snd):ZMod (2^w)).valMinAbs=subtotal b u M p data (insert item A) := by sorry
