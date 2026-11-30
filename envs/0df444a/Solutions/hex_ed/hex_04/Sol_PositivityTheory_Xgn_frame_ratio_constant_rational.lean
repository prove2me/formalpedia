-- Prove2me | solution 1 for PositivityTheory.Xgn.frame_ratio_constant_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:50:01.038812+00:00
-- url     : https://prove2.me/submissions/d42c9ae7-6a0d-4952-816c-b819d3686806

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
import Theorems.hex_30.hex_3b.Thm_PositivityTheory_Xgn_FrameRatioConstant_ratio_spec
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_71.hex_d9.Thm_PositivityTheory_Xgn_mem_of_fixed_by_automorphisms
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open PositivityTheory.Xgn.FrameRatioConstant
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (U : Set (Xo.XF c)) (τ : E →+* ℂ) (φ φ' : FrameFn Xo c) (κ : ℂ), τ (H.rt : E) = H.rt0 → IsLineFn U τ φ → IsLineFn U τ φ' → (∀ y v w, IsFramed U τ (algebraMap c.F ℂ) y v w → φ' ℂ y v w = κ * φ ℂ y v w) → ∃ x : c.F, x ≠ 0 ∧ ∀ (F : Type) [Field F] (βF : c.F →+* F) y v w, IsFramed U τ βF y v w → φ' F y v w = βF x * φ F y v w := by
  intro E _ _ _ H D l Xo c U τ φ φ' κ _ h h' hκ
  by_cases hex : ∃ (F : Type) (_ : Field F) (β : c.F →+* F) (y : Sp F ⟶ Xo.XF c) (v : Vecs y D.p) (w : Vecs y D.q),
      IsFramed U τ β y v w
  · obtain ⟨F₀, _, β₁, y₁, v₁, w₁, hf₁⟩ := hex
    obtain ⟨k, _, β₀, -, j, r, hr, -, hj, -, hall⟩ := ratio_spec h h' hκ hf₁
    have hjr := hall j hj
    have hmem : κ ∈ c.F := by
      refine PositivityTheory.Xgn.mem_of_fixed_by_automorphisms c.F κ c.fin fun g hg => ?_
      have := hall (g.toRingHom.comp j) (by
        rw [RingHom.comp_assoc, hj]
        ext a
        exact hg a a.2)
      rw [RingHom.comp_apply, hjr] at this
      exact this
    refine ⟨⟨κ, hmem⟩, fun h0 => ?_, fun F _ βF y v w hf => ?_⟩
    · have : κ = 0 := congrArg Subtype.val h0
      exact (map_ne_zero j).2 hr (hjr.trans this)
    · obtain ⟨k', _, β₀', f, j', r', -, hβ, hj', e, hall'⟩ := ratio_spec h h' hκ hf
      have : r' = β₀' ⟨κ, hmem⟩ := j'.injective (by
        rw [hall' j' hj']
        exact (DFunLike.congr_fun hj' ⟨κ, hmem⟩).symm)
      rw [e, this, ← hβ]
      rfl
  · exact ⟨1, one_ne_zero, fun F _ βF y v w hf => absurd ⟨F, inferInstance, βF, y, v, w, hf⟩ hex⟩
end PositivityTheory.Xgn
