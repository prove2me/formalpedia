-- Prove2me | solution 1 for PositivityTheory.HtPt.Rg.isAbFactor_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:16:45.413131+00:00
-- url     : https://prove2.me/submissions/338d50b1-9a71-4129-a9e4-cf4d8530d75f

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_d4.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RgProd
import Definitions.hex_4e.hex_c2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RgAmple
import Definitions.hex_60.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsAbFactorTens
import Theorems.hex_03.hex_0a.Thm_PositivityTheory_HtPt_Rg_tens_map
import Theorems.hex_22.hex_47.Thm_PositivityTheory_HtPt_Rg_tens_mono
import Theorems.hex_7b.hex_64.Thm_PositivityTheory_HtPt_Rg_ample_prod
import Theorems.hex_98.hex_e3.Thm_PositivityTheory_HtPt_Rg_isTorsPts_prod
import Theorems.hex_da.hex_f9.Thm_PositivityTheory_HtPt_Rg_torsFun_prod
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rg
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace PositivityTheory.HtPt.Rg
theorem _root_.solution {p : ℕ} {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    {M₁ : Submodule R (N₁ → C)} {M₂ : Submodule R (N₂ → C)} (h₁ : IsAbFactor p M₁)
    (h₂ : IsAbFactor p M₂) : IsAbFactor p (tens M₁ M₂) := by
  obtain ⟨A, x, L, hA, hL, hAmp, T, N, inst, pt, hpt, i, π, hπ, hs, hM⟩ := h₁
  obtain ⟨A', x', L', hA', hL', hAmp', T', N', inst', pt', hpt', i', π', hπ', hs', hM'⟩ := h₂
  obtain ⟨hAA, L₂, hL₂, hAmp₂⟩ := ample_prod R A A' L L' hA hL hAmp hA' hL' hAmp'
  have key : (tens (torsFun C T pt) (torsFun C T' pt')).map
      (LinearMap.funLeft R C (Prod.map (i ∘ π) (i' ∘ π'))) ≤ tens (torsFun C T pt) (torsFun C T' pt') := by
    rw [tens_map]
    apply tens_mono
    · rintro _ ⟨g, hg, rfl⟩
      exact hs g hg
    · rintro _ ⟨g, hg, rfl⟩
      exact hs' g hg
  refine ⟨A ⊗ A', inferInstance, L₂, hAA, hL₂, hAmp₂, prodRep T T', N × N', inferInstance,
    fun z => lift (pt z.1) (pt' z.2), isTorsPts_prod hpt hpt', i.prodMap i', π.prodMap π', ?_, ?_, ?_⟩
  · intro z
    exact Prod.ext (hπ z.1) (hπ' z.2)
  · intro g hg
    rw [torsFun_prod C T T' hpt hpt'] at hg ⊢
    exact key ⟨g, hg, rfl⟩
  · rw [torsFun_prod C T T' hpt hpt', hM, hM']
    exact (tens_map _ _ i i').symm
end PositivityTheory.HtPt.Rg
