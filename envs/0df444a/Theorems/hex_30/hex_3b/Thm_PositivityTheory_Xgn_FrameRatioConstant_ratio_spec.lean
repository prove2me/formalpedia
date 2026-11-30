-- Prove2me | Theorems.hex_30.hex_3b.Thm_PositivityTheory_Xgn_FrameRatioConstant_ratio_spec
-- name    : PositivityTheory.Xgn.FrameRatioConstant.ratio_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:11:08.43841+00:00
-- url     : https://prove2.me/theorems/303b3767-1e17-59f6-ba00-25cc800dc91f
-- title:
--   Frame Ratio Constant: ratio spec
-- statement:
--   The Frame Ratio Constant construction uses the ratio spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FrameRatioConstantRational.lean#L38-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FrameRatioConstantRational.lean#L38-L61

import Mathlib
import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_c5.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFramesInvertibleChange
import Definitions.hex_bb.hex_f0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FramedPointSpecialization
import Definitions.hex_11.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfFixedByAutomorphisms
import Definitions.hex_b7.hex_e3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FrameRatioConstantRational
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FrameRatioConstant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem PositivityTheory.Xgn.FrameRatioConstant.ratio_spec {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ φ' : FrameFn Xo c} {κ : ℂ} (h : IsLineFn U τ φ)
    (h' : IsLineFn U τ φ')
    (hκ : ∀ y v w, IsFramed U τ (algebraMap c.F ℂ) y v w → φ' ℂ y v w = κ * φ ℂ y v w)
    {F : Type} [Field F] {β : c.F →+* F} {y : Sp F ⟶ Xo.XF c} {v : Vecs y D.p}
    {w : Vecs y D.q} (hf : IsFramed U τ β y v w) :
    ∃ (k : Type) (_ : Field k) (β₀ : c.F →+* k) (f : k →+* F) (j : k →+* ℂ) (r : k), r ≠ 0 ∧ f.comp β₀ = β ∧
      j.comp β₀ = algebraMap c.F ℂ ∧ φ' F y v w = f r * φ F y v w ∧
      ∀ j' : k →+* ℂ, j'.comp β₀ = algebraMap c.F ℂ → j' r = κ := by sorry
