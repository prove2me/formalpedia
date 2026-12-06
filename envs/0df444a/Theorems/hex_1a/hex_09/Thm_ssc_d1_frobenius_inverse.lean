-- Prove2me | Theorems.hex_1a.hex_09.Thm_ssc_d1_frobenius_inverse
-- name    : ssc_d1_frobenius_inverse
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:32.010842+00:00
-- url     : https://prove2.me/theorems/1a09d11f-73c5-563d-a4a2-ffc235f81399
-- title:
--   A polynomial-length inverse computation in the coefficient extension
-- statement:
--   For every unit in the monic extension with irreducible reduction modulo two, a seed obtained by repeated squaring and Newton steps gives its exact inverse at the target precision.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_78.hex_b6.Def_SscInverseSeed
import Definitions.hex_71.hex_ca.Def_SscExtension

open Ssc Ssc.D1

theorem ssc_d1_frobenius_inverse {A : Type} (p d : ℕ) (f : Polynomial (Scalars p)) (mon : f.Monic)
    (degree : f.natDegree=d+1) (irr : Irreducible (f.map (reduction p))) (ops : RingCode A)
    (read : A→AdjoinRoot f) (arithmetic : ops.Correct read) (one x : A) (oneValue : read one=1) (unit : IsUnit (read x)) :
    read x*read (RingCode.refineInverse ops one x (p+1) (FrobeniusSeed.seed ops one x d))=1 := by sorry
