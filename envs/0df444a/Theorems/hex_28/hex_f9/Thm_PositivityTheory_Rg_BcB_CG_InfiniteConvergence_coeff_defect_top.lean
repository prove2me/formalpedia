-- Prove2me | Theorems.hex_28.hex_f9.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_coeff_defect_top
-- name    : PositivityTheory.Rg.BcB.CG.InfiniteConvergence.coeff_defect_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:08.887564+00:00
-- url     : https://prove2.me/theorems/28f9b59b-23b5-5a62-ac7b-66dd8a990ee7
-- title:
--   Infinite Convergence: coeff defect top
-- statement:
--   The Infinite Convergence construction uses the coeff defect top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L114-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L114-L136

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open PositivityTheory.RgBcC.Bridge
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.InfiniteConvergence

theorem PositivityTheory.Rg.BcB.CG.InfiniteConvergence.coeff_defect_top (t : ℕ → ℂ) (m N r : ℕ) (R : ℂ[X]) (hR : ∀ i, r < i → R.coeff i = 0) :
    (defect t m N R).coeff (r + N) = ((r : ℂ) - t 0) * R.coeff r := by sorry
