-- Prove2me | Theorems.hex_22.hex_70.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_RK_proj_comb
-- name    : PositivityTheory.Rg.Sw.AbsSt.Proj.RK.proj_comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:19:45.65613+00:00
-- url     : https://prove2.me/theorems/2270868d-adf7-4a34-b9c7-516769b216d5
-- title:
--   RK: proj comb
-- statement:
--   The RK construction uses the proj comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RepKerP.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RepKerP.lean#L124-L126

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
import Definitions.hex_fd.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RepKerP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Proj
open PositivityTheory.Rg.Sw.AbsSt.Proj.RK
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
variable {N : ℕ} (φ : Fin N → H → ℂ)

theorem PositivityTheory.Rg.Sw.AbsSt.Proj.RK.proj_comb (hc : ∀ i, Continuous (φ i)) (hli : LinearIndependent ℂ φ) (d : Fin N → ℂ) :
    proj μ φ (fun x => ∑ l, d l * φ l x) = fun x => ∑ l, d l * φ l x := by sorry
