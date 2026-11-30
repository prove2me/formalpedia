-- Prove2me | solution 1 for ThreeSumApsp.WordRam.exists_solves_of_dominated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:16:04.972251+00:00
-- url     : https://prove2.me/submissions/7b685df9-59ca-4b5e-a4f3-07993d48d503

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Mathlib.Tactic.Linarith
import Definitions.hex_cf.hex_4c.Def_Submission_ThreeSumApsp_Machine_Solving
import Theorems.hex_7c.hex_66.Thm_ThreeSumApsp_WordRam_Solves_mono
import Theorems.hex_a5.hex_6e.Thm_ThreeSumApsp_WordRam_IsDataStructure_mono
import Theorems.hex_0a.hex_7a.Thm_ThreeSumApsp_Dominated_const_mul_of_nonneg


set_option autoImplicit false
section
open ThreeSumApsp ThreeSumApsp.WordRam
open EndStatement (Instr)
open Filter
namespace ThreeSumApsp.WordRam
theorem _root_.solution {prob : Problem} {dom dom' : prob.Inst → Prop}
    {f f' : prob.Inst → ℝ}
    (h : ∃ (P : List Instr) (b : ℕ) (C : ℝ), Solves prob P b dom fun x => C * f x)
    (hdom : ∀ x, dom' x → dom x) (hf : Dominated dom' f f')
    (hf0 : ∀ x, dom' x → 0 ≤ f x := by intro _ _; positivity) :
    ∃ (P : List Instr) (b : ℕ) (C : ℝ), Solves prob P b dom' fun x => C * f' x := by
  obtain ⟨P, b, C, h⟩ := h
  obtain ⟨K, -, hf⟩ := hf.const_mul_of_nonneg C hf0
  exact ⟨P, b, K, h.mono le_rfl hdom hf⟩
end ThreeSumApsp.WordRam
