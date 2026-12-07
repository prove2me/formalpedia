-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece.exists_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:26.761098+00:00
-- url     : https://prove2.me/submissions/4a699371-66d9-451f-86f5-9a3a06dc651f

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_de.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinatesStatement
import Definitions.hex_82.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityPropertiesStatement
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_b9.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CcPreserving
import Theorems.hex_47.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_zero
import Theorems.hex_e2.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_orth_mem_dom
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
theorem _root_.solution (X : Data E r) : ∃ C : Set (Frame X.Ψ r), C.Countable ∧ (∀ x ∈ C, IsOrth X x) ∧
    ∀ y ∈ X.dom, ∃ x ∈ C, ∃ w ∈ OmF X x, ∃ b ∈ Bor X.Ψ r, y = rmul (cpt X x w) b := by
  have hlu := fun x : {x : Frame X.Ψ r // IsOrth X x} => lu_holds r X x.1 x.2
  choose Δ zOf bOf hD _ _ _ hsplit hinv using hlu
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => {y | Δ x y ≠ 0})
    (fun x => isOpen_ne_fun (hD x).continuous continuous_const)
  refine ⟨Subtype.val '' T, hTc.image _, ?_, fun y hy => ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.2
  obtain ⟨x1, h1, b, hb, e⟩ := ortho_holds r X y hy
  have hz : (0 : ReciprocityTheory.L2DbarEstimates.V (nd X)) ∈ OmF X x1 := by
    show cpt X x1 0 ∈ X.dom
    rw [PoinPf.cpt_zero]
    exact PoinPf.orth_mem_dom X h1
  have hy' : y ∈ ⋃ x, {y | Δ x y ≠ 0} := Set.mem_iUnion.2 ⟨⟨x1, h1⟩, by
    have := (hinv ⟨x1, h1⟩ 0 hz b hb).1
    rwa [PoinPf.cpt_zero, ← e] at this⟩
  rw [← hT] at hy'
  obtain ⟨x, hxT, hne⟩ := Set.mem_iUnion₂.1 hy'
  obtain ⟨h2, h3, h4⟩ := hsplit x y hy hne
  exact ⟨x.1, ⟨x, hxT, rfl⟩, _, h2, _, h3, h4⟩
end GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
