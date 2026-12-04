-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.scalarAgreeRatC_of_scalT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:06:17.27374+00:00
-- url     : https://prove2.me/submissions/03933a4d-5b5c-4f59-b133-f641c9599ef7

import Mathlib
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_e7.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGenerators_ScalarEquivOfGen
import Definitions.hex_a2.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ScalarAgreeRatCOfScalT
import Theorems.hex_5e.hex_32.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameNormalVectorScalars_agree_pair
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
  Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.L2.SG.Pf.RowForm.ClassFrameNormalVectorScalars
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (κ : Formalism.L2.SG.TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (hS : ScalTC X Y u u' κ) : ScalarAgreeRatC X Y u u' κ := by
  intro R ρ s₁ s₂ _ _
  obtain ⟨hG₁, hn₁, hr₁, hk₁⟩ := s₁.2
  obtain ⟨hG₂, hn₂, hr₂, hk₂⟩ := s₂.2
  have h := (hS s₁.1 s₂.1 hG₁ hG₂ hn₁ hn₂ (hr₁.trans hr₂.symm)).2 (hk₁.trans hk₂.symm)
  have h2 : Formalism.L2.SG.TermOp.scalT s₁.1 s₂.1 := h.2
  obtain ⟨⟨hl, -⟩, hs0, hsc⟩ := h2
  exact agree_pair X Y u u' s₁.1 s₂.1 hG₁ hG₂ hl hs0 hsc
end Formalism.L2.SG.Pf.RowForm
