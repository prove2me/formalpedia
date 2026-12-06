-- Prove2me | Theorems.hex_2e.hex_17.Thm_ssc_tm_signed_word_add
-- name    : ssc_tm_signed_word_add
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:34.44684+00:00
-- url     : https://prove2.me/theorems/2e17f8d6-f7e6-5de3-8174-5fce701cc2b6
-- title:
--   Signed modular addition on the four-symbol tape
-- statement:
--   For signed integers encoded in two interleaved lanes of width w, the eight-state machine halts after exactly 3w transitions within the 2w+1-cell interval. Its second output lane contains the signed sum modulo two to the w.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), single-tape addition for the arithmetic in Appendix D. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery

open Ssc Ssc.D1 Ssc.D1.RationalJet

theorem ssc_tm_signed_word_add (w : ℕ) (x y : ℤ) (L R : List Symbol) (atPos : ℤ) :
    let pairs := residuePairs w x y
    let result := addPairs pairs false
    let top := atPos+2*(w:ℤ)
    let last := arithmeticCfg (addRead result.2) ((pairWord result.1).reverse++L) (.sep::R) top
    Segment addMachine atPos top (arithmeticCfg (addRead false) L (pairWord pairs++.sep::R) atPos)
      (3*w) last ∧ Turing.TM0.step addMachine last.1=none ∧
      (bitsValue (result.1.map Prod.snd):ZMod (2^w))=((x+y:ℤ):ZMod (2^w)) := by sorry
