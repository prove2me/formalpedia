-- Prove2me | solution 2 for P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_nU_mem__faf9e6d60c27
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:49.105673+00:00
-- url     : https://prove2.me/submissions/f7c4f53b-4b2f-4f41-b711-bc5f8fd9ed96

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
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
theorem _root_.solution {h : Matrix (Fin n) (Fin n) ℂ} (hh : h.IsHermitian) : ∃ x : GR n, mR x = nU h :=
  ⟨mkGR (nU h) (inG_upper hh), rfl⟩
end PositivityTheory.Rg.Sw.HSt.HolTPf
