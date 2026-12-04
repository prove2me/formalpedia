-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.classFrameAll_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:08:56.265242+00:00
-- url     : https://prove2.me/submissions/d45be373-5620-47b3-8019-1e2e9e59be23

import Mathlib
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_a2.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ScalarAgreeRatCOfScalT
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Definitions.hex_9f.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameSDecomp
import Definitions.hex_73.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameAll
import Theorems.hex_2d.hex_6a.Thm_Formalism_L2_SG_Pf_RowForm_classFrameAll_pi_inv
import Theorems.hex_e4.hex_10.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameLeviDecomposition_pi_levi
import Theorems.hex_1a.hex_9b.Thm_Formalism_L2_SG_Pf_RowForm_dFrameMoveHC_holds
import Theorems.hex_c2.hex_a2.Thm_Formalism_L2_SG_Pf_RowForm_sDecompC_holds
import Theorems.hex_2e.hex_e2.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p1
import Theorems.hex_23.hex_6b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p2
import Theorems.hex_cb.hex_3a.Thm_Formalism_L2_SG_RealObj_InfCut_hsetU_sub
import Theorems.hex_48.hex_9d.Thm_Formalism_L2_SG_RealObj_InfCut_sinfU_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Formalism.L2.SG.Full.Full X)
  (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
  (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (sd C Th : ℝ)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' (X.Fu u) (Y.what₂ u))
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (γ g g' h h' : X.B.I.Ginf) (hg : g ∈ X.SinfU u) (hg' : g' ∈ X.SinfU u')
    (hD : Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' (g * γ * g'⁻¹) h h') :
    ∃ k k', Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' γ k k' ∧
      X.piU u k⁻¹ = X.piU u h⁻¹ * X.piU u g ∧ X.piU u' k' = X.piU u' g'⁻¹ * X.piU u' h' := by
  have hgi := Formalism.L2.SG.RealObj.InfCut.sinfU_inv X u hg
  have hgi' := Formalism.L2.SG.RealObj.InfCut.sinfU_inv X u' hg'
  obtain ⟨n, hn, a, ha, e⟩ := sDecompC_holds X u g⁻¹ hgi
  obtain ⟨n', hn', a', ha', e'⟩ := sDecompC_holds X u' g'⁻¹ hgi'
  have hM := dFrameMoveHC_holds X u u' i0 i0' _ h h' n a n' a' hD hn ha hn' ha'
  have eγ : n * a * (g * γ * g'⁻¹) * a'⁻¹ * n'⁻¹ = γ := by
    have e0 : n * a * (g * γ * g'⁻¹) * a'⁻¹ * n'⁻¹ = n * a * (g * γ * g'⁻¹) * (n' * a')⁻¹ := by group
    rw [e0, ← e, ← e']
    group
  rw [eγ] at hM
  have hh := Formalism.L2.SG.RealObj.InfCut.hsetU_sub X u hD.1
  have hh' := Formalism.L2.SG.RealObj.InfCut.hsetU_sub X u' hD.2.1
  have hk := Formalism.L2.SG.RealObj.InfCut.hsetU_sub X u hM.1
  have p1 : X.piU u (a * h) = X.piU u g⁻¹ * X.piU u h := by
    rw [ClassFrameLeviDecomposition.pi_levi X u hn ha hh, ← e]
    rfl
  have p2 : X.piU u' (a' * h') = X.piU u' g'⁻¹ * X.piU u' h' := by
    rw [ClassFrameLeviDecomposition.pi_levi X u' hn' ha' hh', ← e']
    rfl
  exact ⟨a * h, a' * h', hM, classFrameAll_pi_inv X u hk hg hh p1, p2⟩
end Formalism.L2.SG.Pf.RowForm
