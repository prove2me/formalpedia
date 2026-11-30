-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.l2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:22:29.774213+00:00
-- url     : https://prove2.me/submissions/b5b2612a-2d6d-495e-995c-7520dc91c7dc

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_9f.hex_47.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_Run_eLa_ge
import Theorems.hex_e7.hex_c4.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_span_of_fin
import Theorems.hex_b2.hex_6b.Thm_P2M_Formalism_MainNotions_Gaps_LocalGlobalPassage_l1__6ba39652f38e
import Theorems.hex_5a.hex_76.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_qlen_gen
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_fd.hex_96.Thm_Formalism_EigenvalueLevelCeiling_idxRules_len_map
import Theorems.hex_bc.hex_9f.Thm_Formalism_EigenvalueLevelCeiling_idxRules_lidx_of_le
import Theorems.hex_6f.hex_37.Thm_Formalism_EigenvalueLevelCeiling_idxRules_span_map
import Theorems.hex_49.hex_81.Thm_P2M_Formalism_EigenvalueLevelCeiling_localization_map__dea12fd01409


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
open Formalism.EigenvalueLevelCeiling
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (Q : Run D B P) (H1 : ∀ la : HeightOneSpectrum (𝓞 B.KO), LengthLocalizationLeCompletion (K := B.KO) (F := Q.X.Forms) la)
    (H1b : ∀ la : HeightOneSpectrum (𝓞 B.KO), CompletionPreservesFinrank (K := B.KO) (F := Q.X.Forms) la)
    (H1c : ∀ la : HeightOneSpectrum (𝓞 B.KO), CompletionSpanContainment (K := B.KO) (F := Q.X.Forms) la)
    (hM : Submodule.IsLattice B.KO Q.M0) (h : Q.Concl) :
    ∃ r : HeightOneSpectrum (𝓞 B.KO) → ℝ, (∀ la, 0 ≤ r la) ∧ Summable (fun la => r la * Formalism.BasicNotions.lw B.KO la) ∧
      (∑' la, r la * Formalism.BasicNotions.lw B.KO la) ≤ Q.β ∧ ∀ la,
        Submodule.span B.KO ((Q.M0 ⊓ Q.Th0 : Submodule (𝓞 B.KO) _) : Set (B.Cusp Q.jn Q.ka)) = ⊤ ∧
        ∀ e0 : ℤ, (Q.T : ℝ) * Q.nus la ≤ (e0 : ℝ) → ∀ W0 : Submodule B.KO (B.Cusp Q.jn Q.ka),
          (lidx la.asIdeal (Q.M0 ⊓ W0.restrictScalars (𝓞 B.KO)) (Q.M0 ⊓ Q.Th0 ⊓ W0.restrictScalars (𝓞 B.KO)) : ℝ) ≤
            (e0 : ℝ) * (finrank B.KO W0 : ℝ) + r la := by
  obtain ⟨r, h0, h1, h2, h3⟩ := h
  refine ⟨r, h0, h1, h2, fun la => ?_⟩
  set φ : B.Cusp Q.jn Q.ka →ₗ[B.KO] Q.X.Forms := Q.X.inc Q.ka with hφ
  have hinj : Function.Injective φ := Q.X.inc_inj Q.ka
  have hinj' : Function.Injective (φ.restrictScalars (𝓞 B.KO)) := hinj

  have key : ∀ e0 : ℤ, (Q.T : ℝ) * Q.nus la ≤ (e0 : ℝ) → ∀ W0 : Submodule B.KO (B.Cusp Q.jn Q.ka),
      Module.length (𝓞 B.KO) (↥(localization₂ la.asIdeal (Q.M0 ⊓ W0.restrictScalars (𝓞 B.KO))) ⧸
        (localization₂ la.asIdeal (Q.M0 ⊓ W0.restrictScalars (𝓞 B.KO) ⊓ Q.Th0)).comap
          (localization₂ la.asIdeal (Q.M0 ⊓ W0.restrictScalars (𝓞 B.KO))).subtype) ≠ ⊤ ∧
      ((locLen la.asIdeal (Q.M0 ⊓ W0.restrictScalars (𝓞 B.KO)) (Q.M0 ⊓ W0.restrictScalars (𝓞 B.KO) ⊓ Q.Th0) : ℕ) : ℝ) ≤
        (e0 : ℝ) * (finrank B.KO W0 : ℝ) + r la := by
    intro e0 he0 W0
    have hW : W0.map φ ≤ Submodule.span B.KO ((Q.X.Msup Q.ka : Submodule (𝓞 B.KO) Q.X.Forms) : Set Q.X.Forms) := by
      have e1 : Submodule.span B.KO ((Q.X.Msup Q.ka : Submodule (𝓞 B.KO) Q.X.Forms) : Set Q.X.Forms) =
          (Submodule.span B.KO (Q.M0 : Set _)).map φ := idxRules_span_map φ Q.M0
      rw [e1, hM.span_eq_top]
      exact Submodule.map_mono le_top
    have hV : locKC la (W0.map φ) ≤ Q.X.locK la (Q.X.Msup Q.ka) := H1c la (Q.X.Msup Q.ka) (W0.map φ) hW
    obtain ⟨hfin, hle⟩ := h3 la e0 he0 (locKC la (W0.map φ)) hV
    rw [qlen_gen] at hfin hle
    have hl1 := l1' la (H1 la) (Q.X.Msup Q.ka) (Q.X.Theta Q.S Q.ka Q.wL Q.wF Q.T) (W0.map φ) hfin
    have eA : Q.X.Msup Q.ka ⊓ (W0.map φ).restrictScalars (𝓞 B.KO) =
        (Q.M0 ⊓ W0.restrictScalars (𝓞 B.KO)).map (φ.restrictScalars (𝓞 B.KO)) := by
      rw [Submodule.map_inf _ hinj']
      rfl
    have eT : Q.X.Msup Q.ka ⊓ (W0.map φ).restrictScalars (𝓞 B.KO) ⊓ Q.X.Theta Q.S Q.ka Q.wL Q.wF Q.T =
        (Q.M0 ⊓ W0.restrictScalars (𝓞 B.KO) ⊓ Q.Th0).map (φ.restrictScalars (𝓞 B.KO)) := by
      rw [eA]
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hx'⟩
    rw [eT, eA, localization_map₄, localization_map₄, idxRules_len_map _ hinj'] at hl1
    have hdim : finrank (la.adicCompletion B.KO) (locKC la (W0.map φ)) = finrank B.KO W0 := by
      rw [H1b la _ inferInstance]
      exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hinj W0)).symm
    rw [hdim] at hle
    unfold locLen
    exact ⟨ne_top_of_le_ne_top hfin hl1, le_trans (by exact_mod_cast ENat.toNat_le_toNat hl1 hfin) hle⟩
  constructor
  · have h4 := span_of_fin (K := B.KO) la _ _ (key _ (Q.eLa_ge la) ⊤).1
    rw [Submodule.restrictScalars_top, inf_top_eq] at h4
    rw [eq_top_iff, ← hM.span_eq_top]
    exact Submodule.span_le.mpr h4
  · intro e0 he0 W0
    rw [inf_right_comm, idxRules_lidx_of_le la.asIdeal inf_le_left]
    exact (key e0 he0 W0).2
end Formalism.MainNotions.Gaps.LocalGlobalPassage
