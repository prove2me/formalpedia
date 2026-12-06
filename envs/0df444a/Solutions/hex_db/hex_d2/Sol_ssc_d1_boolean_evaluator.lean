-- Prove2me | solution 1 for ssc_d1_boolean_evaluator
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:16.945863+00:00
-- url     : https://prove2.me/submissions/4efed66d-8e18-4fc8-89b1-a1c30c2eae13

import Definitions.hex_bb.hex_bb.Def_SscVertexResources
import Definitions.hex_2b.hex_2b.Def_SscBooleanLift
import Definitions.hex_4f.hex_a7.Def_SscQueryLayout
import Theorems.hex_8c.hex_d5.Thm_ssc_tm_polynomial_routine
import Theorems.hex_b6.hex_eb.Thm_ssc_d1_boolean_vertex_run

open Ssc Ssc.D1

attribute [local irreducible] VertexProgram.evaluator

set_option maxHeartbeats 650000 in
set_option maxRecDepth 8192 in
theorem solution :
    ∃ (q : ℕ) (M : Machine q) (b : ℕ), 0<b ∧
      ∀ (s p l r e : ℕ) (G : Network l r e), Evaluates M 1 b (booleanLift s p G) (booleanEntry s p G) := by
  obtain ⟨q,M,b,hb,machine⟩ := ssc_tm_polynomial_routine VertexProgram.evaluator VertexResources.evaluatorPoly
  refine ⟨q,M,b,hb,?_⟩
  intro s p l r e G
  let I := booleanLift s p G
  let n := I.s+(encode I).length+2
  intro v args arity
  have hn : 2≤n := by dsimp [n]; omega
  have len : (query I v args).length≤3*n+2 := (QueryLayout.size I v args arity).trans (by dsimp [n]; omega)
  obtain ⟨t,time,halt⟩ := machine n (query I v args) hn len (QueryLayout.clean I v args)
  have out := ssc_d1_boolean_vertex_run s p G v args
  dsimp only [I] at halt
  rw [out] at halt
  refine ⟨t,halt,?_⟩
  have le : (t : ℝ)≤(n:ℝ)^b := by exact_mod_cast time
  have hpos : 0≤(1:ℝ)*(I.s:ℝ)^(9/10:ℝ) := by positivity
  have big := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hpos
  simpa [n,I] using le.trans (le_mul_of_one_le_right (by positivity) big)
