-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CR.fderiv_F0E_low
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:17:00.038491+00:00
-- url     : https://prove2.me/submissions/f42d1a1c-b1ce-49c6-85c3-63cbf23acd96

import Definitions.hex_fd.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DifferentiableAtFirstCayleyBlock
import Definitions.hex_90.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicSectionLoweringInvariant
import Theorems.hex_c9.hex_a4.Thm_PositivityTheory_Rg_Sw_HSt_CR_da_F0E
import Theorems.hex_f1.hex_fe.Thm_PositivityTheory_Rg_Sw_HSt_CR_fderiv_line_zero
import Theorems.hex_2d.hex_64.Thm_PositivityTheory_Rg_Sw_HSt_CR_holomorphic_section_lowering_invariant
import Theorems.hex_69.hex_6c.Thm_PositivityTheory_Rg_Sw_HSt_CR_line_low
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution (m : ℕ) (e : ℤ) (x : M2 n) (h0 : x.det ≠ 0) (h : (u1 x).det ≠ 0)
    (Q : Matrix (Fin n) (Fin n) ℂ) : fderiv ℂ (holomorphicScalarSection m e) x (x * lowQ Q) = 0 := by
  exact fderiv_line_zero (da_F0E m e x h0 h) _ fun τ => by rw [line_low, holomorphic_section_lowering_invariant]
