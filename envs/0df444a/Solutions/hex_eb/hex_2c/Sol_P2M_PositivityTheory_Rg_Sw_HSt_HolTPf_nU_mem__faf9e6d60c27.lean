-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_nU_mem__faf9e6d60c27
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:36:14.954571+00:00
-- url     : https://prove2.me/submissions/3eea77aa-5a06-4492-b5e4-7df53c4aee98

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
import Theorems.hex_9b.hex_e2.Thm_PositivityTheory_Rg_Sw_LVs_HolB_inG_upper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
theorem solution {h : Matrix (Fin n) (Fin n) ℂ} (hh : h.IsHermitian) : ∃ x : GR n, mR x = nU h := by
  exact ⟨mkGR (nU h) (inG_upper hh), rfl⟩
