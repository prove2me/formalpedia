-- Prove2me | solution 1 for ssc_tensor_from_d1
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:49.526828+00:00
-- url     : https://prove2.me/submissions/d3cd672a-664e-433b-925d-c7c6fa486717

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Theorems.hex_db.hex_d2.Thm_ssc_d1_boolean_evaluator
import Theorems.hex_68.hex_26.Thm_ssc_d1_boolean_machine

open Ssc Ssc.D1

theorem solution (a : ℕ)
    (backend : ∀ (b : ℕ), 0<b → ∀ {q : ℕ} (M : Machine q), Solver (a+1) 1 b (a+1) M) :
    TensorSolver a := by
  obtain ⟨q,M,b,hb,exec⟩ := ssc_d1_boolean_evaluator
  exact ssc_d1_boolean_machine a 1 b M (backend b hb M) exec
