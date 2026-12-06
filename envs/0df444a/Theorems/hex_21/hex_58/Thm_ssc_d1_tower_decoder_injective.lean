-- Prove2me | Theorems.hex_21.hex_58.Thm_ssc_d1_tower_decoder_injective
-- name    : ssc_d1_tower_decoder_injective
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:53.210685+00:00
-- url     : https://prove2.me/theorems/215887f6-734f-5a24-ad97-267f6fd6e88a
-- title:
--   Injectivity of two-level coefficient decoding
-- statement:
--   At positive precision the two monic power bases give an injective decoding of a packed coefficient array.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_7c.hex_21.Def_SscRingCode

open Ssc.D1

theorem ssc_d1_tower_decoder_injective {f : Polynomial ℤ} (mon : f.Monic) (p d k : ℕ) (degree : f.natDegree=d+1) :
    Function.Injective (RingCode.decodeTower (d:=d) (t:=k) f (p+1)) := by sorry
