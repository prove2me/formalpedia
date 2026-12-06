-- Prove2me | Theorems.hex_3c.hex_15.Thm_ssc_d1_root_leaf_value
-- name    : ssc_d1_root_leaf_value
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:10.34238+00:00
-- url     : https://prove2.me/theorems/3c150d5c-f3f6-50af-bf53-817b2f68605d
-- title:
--   Recovering the answer from the root leaf
-- statement:
--   For the actual modulus selected from the input, projecting the constant inner coordinate of every root leaf coefficient gives the exact D.1 output.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_e4.hex_48.Def_SscRootOutput
import Definitions.hex_89.hex_5c.Def_SscRootParameters

open Ssc Ssc.D1

theorem ssc_d1_root_leaf_value (C vdeg : ℕ) (density : 0<C) (I : Input) (entry : Entry I)
    (admiss : Admissible C vdeg I) :
    ∃ (d k p : ℕ) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic),
      I.ell=k+1 ∧ I.prec=p+1 ∧ RootParameters.selected C I.s=List.ofFn w ∧
      RootOutput.bits (leafBlock mon d k I.prec (RingCode.bitVector w) (GraphRows.root k I entry w mon))=record I (value I entry) := by sorry
