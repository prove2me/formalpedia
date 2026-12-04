-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.commonDFrameExactC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:32.998361+00:00
-- url     : https://prove2.me/submissions/8e465d10-64dc-4b2e-a373-21748d264e49

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Theorems.hex_3e.hex_e3.Thm_Formalism_L2_SG_Pf_RowForm_classFrameOO1_one_mem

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (hP : PtValueC X Y u u' vR i0 i0' νq κ) (hPair : PairDFrameC X Y u u' i0 i0' κ) :
    CommonDFrameExactC X Y u u' i0 i0' κ := by
  intro R ρ
  by_cases hex : ∃ s₀ : LiftT X Y u u' κ R ρ, s₀.1.relevant
  · obtain ⟨s₀, h₀⟩ := hex
    obtain ⟨h, h', hD, -⟩ := hP R ρ s₀ h₀
    exact ⟨h, hD.1, h', hD.2.1, fun s hs => hPair R ρ s₀ s h₀ hs h h' hD⟩
  · exact ⟨1, classFrameOO1_one_mem X u, 1, classFrameOO1_one_mem X u', fun s hs => absurd ⟨s, hs⟩ hex⟩
end Formalism.L2.SG.Pf.RowForm
