-- Prove2me | Theorems.hex_09.hex_1f.Thm_ssc_d1_machine_leaf_factor
-- name    : ssc_d1_machine_leaf_factor
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:39.912268+00:00
-- url     : https://prove2.me/theorems/091fa579-c52f-5785-8880-ea42b42daa9f
-- title:
--   Read and multiply one vertex
-- statement:
--   The same finite program reads one tagged vertex with ordered ports and incorporates its coefficient into the partial product.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_eb.hex_04.Def_SscLeafLedger

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_machine_leaf_factor {states} (M : Machine states) : ∃ D : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (row : Row n I.left I.right d k) (x : Fin n→Bool) (tail : List Bool) (z : SampleBlock d k q) (s : Store LeafProduct.Size) (B : ℕ),
    let low := RingCode.bitVector (p:=q) w
    let ops := RingCode.tower (t:=k) q low
    let c := TapeCodec.block d k q
    let params := CoefficientMachine.parameters d k q low
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → VertexCall.InputWords I w x k q (s ∘ vertex) → VertexCall.WellFormed I row.1.length row.2 →
    s (data 0)=row.2.withPorts row.1++tail → Config params s → s (reg 0)=c.write z →
    ∃ (t : ℕ) (out : Store LeafProduct.Size), t≤B^D*2^(VertexCall.exponent W row.2) ∧
      (body M).Returns (B^D) (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      Fits out B ∧ Preserves s out ∧ Config params out ∧ out counter=(s counter).tail ∧ out (data 0)=tail ∧
      out (reg 0)=c.write (ops.mul z (factor I entry w mon q x row)) := by sorry
