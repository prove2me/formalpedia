-- Prove2me | Theorems.hex_3c.hex_98.Thm_GlobalTheory_ShFam_HorIso_exists_matrix
-- name    : GlobalTheory.ShFam.HorIso.exists_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:29:08.973898+00:00
-- url     : https://prove2.me/theorems/3c98ddab-4aeb-554e-b0bc-434a5e9c68fd
-- title:
--   Hor Iso: exists matrix
-- statement:
--   The Hor Iso construction uses the exists matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalCoordinateLatticeIsometryDetOne.lean#L168-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalCoordinateLatticeIsometryDetOne.lean#L168-L238

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_19.hex_a0.Thm_GlobalTheory_FrameFibre_exists_matrix
import Theorems.hex_c8.hex_9d.Thm_GlobalTheory_IsLatticeEmb_exists_matrix
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fe.hex_ca.Thm_GlobalTheory_PerfectPairing_exists_matrix
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_af.hex_81.Thm_GlobalTheory_SectionCount_exists_matrix
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_d2.Thm_GlobalTheory_SplitGenus_exists_matrix
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7b.hex_0d.Thm_GlobalTheory_ZH_GradedCharts_exists_matrix
import Theorems.hex_cf.hex_df.Thm_GlobalTheory_ZH_TestMap_exists_matrix
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HorIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ShFam.HorIso.exists_matrix (Di : Datum H) {J : Type} [Fintype J] [DecidableEq J] (x : J → Di.La) (hm : Matrix J J E)
    (hx : IsPerBasis Di x hm) (gm : Di.La ≃ₗ[𝓞 E] Di.La) (hg : IsIsom Di gm) :
    ∃ m : Matrix J J E, mᵀ * hm * m.map (IsCMField.complexConj E) = hm ∧
      (∀ (ρ : E →+* ℂ) (f : Di.La →+ ℂ), (∀ (a : 𝓞 E) v, f (a • v) = ρ a * f v) →
        ∀ k, f (gm (x k)) = ∑ j, f (x j) * ρ (m j k)) ∧
      ∀ I : Ideal (𝓞 E), (∀ v, gm v - v ∈ I • (⊤ : Submodule (𝓞 E) Di.La)) →
        ∃ d : 𝓞 E, d - 1 ∈ I ∧ m.det = d := by sorry
