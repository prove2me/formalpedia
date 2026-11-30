-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.finite_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:31:48.929486+00:00
-- url     : https://prove2.me/submissions/d1994432-55b3-4c59-ac96-800451aa489b

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
namespace PositivityTheory.Xgn.ModelPushforward
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (T : Set B) (hT : T.Finite)
    (h : ∀ M : Ideal B, M.IsMaximal → ∀ b : B,
      ∃ c ∈ Algebra.adjoin A T, c ∉ M ∧ c * b ∈ Algebra.adjoin A T) :
    Module.Finite A B := by
  have htop : Algebra.adjoin A T = ⊤ := by
    rw [eq_top_iff]
    intro b _
    set D := Algebra.adjoin A T
    let I : Ideal D :=
      { carrier := {c | (c : B) * b ∈ D}
        add_mem' := fun {x y} hx hy => by
          change ((x : B) + y) * b ∈ D
          rw [add_mul]; exact D.add_mem hx hy
        zero_mem' := by
          change (0 : B) * b ∈ D
          rw [zero_mul]; exact D.zero_mem
        smul_mem' := fun c x hx => by
          change ((c : B) * x) * b ∈ D
          rw [mul_assoc]; exact D.mul_mem c.2 hx }
    by_contra hb
    have hI : I ≠ ⊤ := fun h => hb (by
      have h1 : (1 : D) ∈ I := h ▸ Submodule.mem_top
      have h2 : (1 : B) * b ∈ D := h1
      rwa [one_mul] at h2)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hI
    have : Algebra.IsIntegral D B := Algebra.IsIntegral.tower_top A
    obtain ⟨M, hM, hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) m (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap D B)).mp Subtype.val_injective]
      exact bot_le)
    obtain ⟨c, hc1, hc2, hc3⟩ := h M hM b
    have h4 : (⟨c, hc1⟩ : D) ∈ m := hle hc3
    rw [← hc] at h4
    exact hc2 h4
  have : Algebra.FiniteType A B := ⟨⟨hT.toFinset, by simpa using htop⟩⟩
  exact Algebra.IsIntegral.finite
end PositivityTheory.Xgn.ModelPushforward
