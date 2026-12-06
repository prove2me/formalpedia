-- Prove2me | Theorems.hex_3f.hex_f6.Thm_ssc_d1_ordered_mode_sum
-- name    : ssc_d1_ordered_mode_sum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:38.294917+00:00
-- url     : https://prove2.me/theorems/3ff68039-66f9-5572-9f61-977f0512b6a0
-- title:
--   Independence of the packet-mode enumeration order
-- statement:
--   For any numbering of the modes and any term in an additive commutative monoid, the depth-first visit sums each affordable code exactly once.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_61.hex_d2.Def_SscModeCodes
import Definitions.hex_d6.hex_39.Def_SscModeEnumeration

open Ssc.D1

theorem ssc_d1_ordered_mode_sum {R : Type} [AddCommMonoid R] {r n p : ℕ} {m : Fin r→Fin r→ℕ}
    (tier : ∀t s,Fin (m t s)→ℕ) (order : Fin n≃Σt,Incoming m t) (hp : 0<p) (term : ModeCode m p→R) :
    visitExponents (fun acc xs=>acc+term (readModeWord p order xs))
      (List.ofFn (fun i=>tier (order i).1 (order i).2.1 (order i).2.2)) (p-1) [] 0=
    (Finset.univ.filter (fun b : ModeCode m p=>codeWeight (fun t s z=>tier t s z+1) b<p)).sum term := by sorry
