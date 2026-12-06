-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DBoundH.entC_adjugate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T03:01:22.770061+00:00
-- url     : https://prove2.me/submissions/0bab787b-00d5-4488-ab78-8c3928b2761f

import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundH
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ} {T : Type} [TopologicalSpace T]

theorem solution {S : Set T} {f : T → Matrix ι ι ℂ} (hf : EntC S f) :
    EntC S (fun z => (f z).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine continuousOn_finset_sum _ fun σ _ => ContinuousOn.const_smul ?_ _
  refine continuousOn_finset_prod _ fun k _ => ?_
  by_cases h : σ k = j
  · simp only [h, Matrix.updateRow_self]; exact continuousOn_const
  · simp only [Matrix.updateRow_ne h]; exact hf (σ k) k
