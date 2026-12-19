-- Prove2me | solution 1 for AutobidInapprox.clause_gadget_bad_sequence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:47:50.011318+00:00
-- url     : https://prove2.me/submissions/2af19a9c-ba8c-4a33-9d3d-7e5d3cc847db

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget
import Theorems.hex_e8.hex_53.Thm_AutobidInapprox_clause_gadget_bad_equilibrium
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (k : ℕ) (hk : 1 ≤ k) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M)
    (T : ℕ) (hT : 1 ≤ T) (α β μ : ℝ) (hβ : 0 ≤ β) (hμ : μ < 1 - 1 / M) :
    ∃ (m : ℕ → Fin (k + 2) → ℝ) (x : ℕ → Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsSecondPriceSeq T β m x ∧
      (clauseGadget k ε M).seqWelfare T x = (1 + ε) * (1 + 1 / M) ∧
      ¬ (clauseGadget k ε M).IsResponsive T α β μ m x := by
  obtain ⟨m, x, heq, hW, hlow⟩ := clause_gadget_bad_equilibrium k ε M hε hM
  have hNR : (clauseGadget k ε M).NoReserve := ⟨fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨hsp, -, hsw⟩ := equilibrium_constant_seq (clauseGadget k ε M) hNR m x heq T hT β hβ
  refine ⟨fun _ => m, fun _ => x, hsp, by rw [hsw, hW], ?_⟩
  rintro ⟨-, hsafe, -⟩
  have h2 : (⟨2, by omega⟩ : Fin (k + 2)) ≠ 0 := by simp [Fin.ext_iff]
  have h2' : (⟨2, by omega⟩ : Fin (k + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have := hsafe ⟨2, by omega⟩ 1 (Finset.mem_Icc.2 ⟨le_rfl, hT⟩)
  have := hlow μ hμ ⟨2, by omega⟩ h2 h2'
  linarith
