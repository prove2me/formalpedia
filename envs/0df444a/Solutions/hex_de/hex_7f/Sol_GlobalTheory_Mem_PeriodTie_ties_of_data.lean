-- Prove2me | solution 1 for GlobalTheory.Mem.PeriodTie.ties_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:07:01.680178+00:00
-- url     : https://prove2.me/submissions/d1672988-2c3c-42f9-9077-2fa028ba9f90

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
import Theorems.hex_25.hex_52.Thm_GlobalTheory_Mem_PeriodTie_isTheta0_lamConj
import Theorems.hex_5c.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_is_theta_zero_iff
import Theorems.hex_74.hex_2a.Thm_GlobalTheory_Glob_ExtraTie_om_eq
import Theorems.hex_22.hex_f6.Thm_GlobalTheory_Mem_Per_Model_om_eq
import Theorems.hex_39.hex_61.Thm_GlobalTheory_Mem_TruePeriods_area_map_unit
import Theorems.hex_56.hex_80.Thm_GlobalTheory_Mem_TruePeriods_conjLat_eq
import Theorems.hex_7d.hex_67.Thm_GlobalTheory_Mem_TruePeriods_norm_eq_one_of_pow
import Theorems.hex_8f.hex_bd.Thm_GlobalTheory_Mem_TruePeriods_om_eq
import Theorems.hex_8f.hex_af.Thm_GlobalTheory_Mem_TruePeriods_perTie_retie
import Theorems.hex_2b.hex_be.Thm_GlobalTheory_Mem_TruePeriods_span_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob GlobalTheory.Mem.TruePeriods
open Formalism.L2.GlobalTheoryTheory
namespace GlobalTheory.Mem.PeriodTie
theorem _root_.solution {D : D7} {δ : ℂ} (hF : FieldOK D.host D.what₂.embLL D.embE) (h : IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ)
    (h2 : g2 (lamOf D D.host.ccK δ) ∈ coefM D) (h3 : g3 (lamOf D D.host.ccK δ) ∈ coefM D) :
    OmegaCompatible (retie D) δ ∧ DataIn D (tor0 D D.host.ccK δ) (coefM D) ∧ ∀ s : D.what₂.LL →+* ℂ,
      ∃ G, IsTheta0 D.host.d (lamConj (coefM D) (conjOf (imEquiv D.what₂.embLL).toRingEquiv s)
          (lamOf D D.host.ccK δ)) G ∧
        (retie D).gx.thOne s ^ 2 = normSq1 (lamConj (coefM D) (conjOf (imEquiv D.what₂.embLL).toRingEquiv s)
          (lamOf D D.host.ccK δ)) G := by
  obtain ⟨hc, hM, -, hth⟩ := perTie_retie hF h h2 h3
  refine ⟨⟨coefM D, inferInstance, (imEquiv D.what₂.embLL).toRingEquiv, fun _ => rfl, hM, fun τ => ?_⟩, hM,
    fun s => ?_⟩
  · have hL : ∀ x, D.what₂.embLL x ∈ coefM D := fun x => ⟨x, rfl⟩
    refine ⟨_, (span_gen hF hL τ).symm, fun s : D.what₂.LL →+* ℂ => ?_⟩
    have hs : ∀ x, s x = rhoOf D.what₂.embLL s (into D (coefM D) hL x) := fun x =>
      (rhoOf_imEquiv D.what₂.embLL s x).symm
    obtain ⟨ζ, hζ, e⟩ := conjLat_eq hF h hL hM _ s hs
    have h1 : (retie D).gx.Om τ s = _ := Model.om_eq D.host hF D.eTau τ s
    rw [e, area_map_unit _ (norm_eq_one_of_pow hζ), hs] at h1
    rw [h1, inv_div]
    rfl
  · obtain ⟨t, ht⟩ := exists_isThetaZero hc hM (rhoOf D.what₂.embLL s)
    exact ⟨_, (is_theta_zero_iff _ _ _).1 (isTheta0_lamConj hc hM _ ht), hth s t ht⟩
end GlobalTheory.Mem.PeriodTie
