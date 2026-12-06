-- Prove2me | Theorems.hex_3b.hex_af.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_CoefTo_prod
-- name    : PositivityTheory.Rg.BcB.CG.InfiniteConvergence.CoefTo.prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:26.865601+00:00
-- url     : https://prove2.me/theorems/3baf2e37-f70c-524f-9b68-6948952b5b7b
-- title:
--   Coef To: prod
-- statement:
--   The Coef To construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L43-L49

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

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

theorem PositivityTheory.Rg.BcB.CG.InfiniteConvergence.CoefTo.prod {ι : Type} [DecidableEq ι] (s : Finset ι) {p : ι → ℕ → ℂ[X]} {q : ι → ℂ[X]}
    (h : ∀ j ∈ s, CoefTo (p j) (q j)) : CoefTo (fun k => ∏ j ∈ s, p j k) (∏ j ∈ s, q j) := by sorry
