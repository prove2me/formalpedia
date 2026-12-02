-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSections_smallSections_of_alt_8b395fb3bac8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:36:54.454305+00:00
-- url     : https://prove2.me/submissions/a5aa96f0-0020-4f84-94f4-07b491d235e3

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_56.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PChartLatSection
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_91.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_MemChartRingZOfMemChartRing
import Theorems.hex_b7.hex_01.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_map_aeval_int_e5acd9e3e67b
import Theorems.hex_92.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_isWeightedHomogeneous_aeval_d0bd039425e8
import Theorems.hex_19.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_exists_section_5550e520846d
import Theorems.hex_31.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_mkF_aeval_forms_c5838cfa1a92
import Theorems.hex_a8.hex_df.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_chart_mem_8ff22a87ada2
import Theorems.hex_1a.hex_08.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_bound_of_chart_07a9104845d8
import Theorems.hex_ae.hex_10.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_extPoints_eq_17e27f278a8b
import Theorems.hex_e2.hex_13.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_mkF_11dd0b252176


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ chartLat)
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
open SmallSectionsEquivalence
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace SmallSections
theorem _root_.solution (hB : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSections.Statement) :
    GroundTheory.Heights₂.Heights.SmallSections.Statement := by
  intro ι _ _ n P D
  refine ⟨fun τ F hF ↦ exists_section P D τ F hF, ?_⟩
  intro N hN d g h r Gs δ hGs τ F hF p q hpq
  refine ⟨chart_mem h hF hpq, fun hsmall ↦ bound_of_chart h hF N ?_ hpq⟩
  intro c hc z hz
  have hgj : ∀ j, IsWeightedHomogeneous (coordDeg n) (g c j)
      (fun k ↦ ((d k : ℤ) + D.deg k).toNat) := fun j ↦ by
    obtain ⟨δ', hδ', hd'⟩ := h.homog c j
    convert hδ' using 1
    funext k
    have := hd' k
    omega
  have hsmall' : ∀ w ∈ conePoints (ofObjects D).ext ℂ,
      ‖eval₂ (Int.castRingHom ℂ) (newPart w) F‖ ≤
        hPlus (ChartForms.ofFormSystem h) (GenSystem.ofIsHomogGenerators hGs) N w ^ τ := by
    intro w hw
    exact hsmall w (by rw [AddBlockEq.extPoints_eq]; exact hw)
  have hval : val P (aeval (g c) F) = aeval (ofObjects D).x F * val P (chartMonomial c d ^ τ) := by
    have e := congrArg (funFieldEquiv P) (mkF_aeval_forms h hc hF)
    rw [funFieldEquiv_mkF, map_mul, funFieldEquiv_mkF, map_aeval_int] at e
    exact e
  have hdeg : ∀ k, (((τ • fun k ↦ ((d k : ℤ) + D.deg k).toNat) k : ℕ) : ℤ) =
      ((τ • d) k : ℕ) + τ * (ofObjects D).deg k := fun k ↦ by
    have := h.nonneg k
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    rw [Int.toNat_of_nonneg this]
    change (τ : ℤ) * (d k + D.deg k) = τ * d k + τ * D.deg k
    ring
  have hB' := (hB ι n P (ofObjects D) (ChartForms.ofFormSystem h)
    (GenSystem.ofIsHomogGenerators hGs) N hN τ).2 F hF hsmall' (aeval (g c) F)
    (chartMonomial c d ^ τ) _ _ (isWeightedHomogeneous_aeval hF hgj)
    ((isWeightedHomogeneous_chartMonomial c d).pow τ) hdeg hval
  exact hB'.2 z hz
end SmallSections
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
