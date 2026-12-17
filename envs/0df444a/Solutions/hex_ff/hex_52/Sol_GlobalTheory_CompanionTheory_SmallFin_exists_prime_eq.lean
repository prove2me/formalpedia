-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallFin.exists_prime_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:49:23.659556+00:00
-- url     : https://prove2.me/submissions/8ba8e0b8-08d1-4d63-9399-53ff8d60b10e

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtension
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignature
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NumberFieldFinitePlaceCompletionEmbedding
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound
import Definitions.hex_8e.hex_c9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_VVAlgebraMapNonneg
import Definitions.hex_59.hex_10.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsPointOfVal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_1c.hex_02.Thm_GlobalTheory_HeightUnique_exists_right_inv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallFin
namespace GlobalTheory.CompanionTheory.SmallFin
theorem _root_.solution {L : Type} [Field L] [NumberField L] (O : ValuationSubring L)
    (x₀ : 𝓞 L) (h0 : x₀ ≠ 0) (hn : (x₀ : L) ∈ O.nonunits) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.valuationSubringAtPrime L = O := by
  have hint : ∀ x : 𝓞 L, (x : L) ∈ O := fun x => ReciprocityTheory.Gal.mem_of_isIntegral_int O x.isIntegral_coe
  let b : 𝓞 L →+* O := (algebraMap (𝓞 L) L).codRestrict O hint
  have hb : ∀ x, ((b x : O) : L) = (x : L) := fun _ => rfl
  have hpm : x₀ ∈ (IsLocalRing.maximalIdeal O).comap b := by
    rw [Ideal.mem_comap]
    obtain ⟨h, hh⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hn
    exact hh
  let v : HeightOneSpectrum (𝓞 L) := ⟨(IsLocalRing.maximalIdeal O).comap b, inferInstance, fun h => by
    rw [h, Ideal.mem_bot] at hpm
    exact h0 hpm⟩
  refine ⟨v, ?_⟩
  haveI : IsLocalization v.asIdeal.primeCompl (v.valuationSubringAtPrime L) :=
    Localization.subalgebra.isLocalization_ofField L v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors
  haveI : IsDiscreteValuationRing (v.valuationSubringAtPrime L) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) v.ne_bot _
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ ?_
  · intro x hx
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj v.asIdeal.primeCompl (⟨x, hx⟩ : v.valuationSubringAtPrime L)
    have hs : IsUnit (b s) := by
      by_contra h'
      exact s.2 h'
    obtain ⟨u, hu⟩ := hs.exists_right_inv
    have h1 : x * ((s : 𝓞 L) : L) = (a : L) := congrArg Subtype.val h
    have h2 : ((s : 𝓞 L) : L) * (u : L) = 1 := by
      rw [← hb]
      exact congrArg Subtype.val hu
    have : x = ((b a * u : O) : L) := by
      push_cast
      rw [hb, ← h1, mul_assoc, h2, mul_one]
    rw [this]
    exact (b a * u).2
  · intro h
    have hx0 : (x₀ : L) ≠ 0 := by exact_mod_cast h0
    have := ((ValuationSubring.mem_nonunits_iff_or O).1 hn).resolve_left hx0
    exact this (h ▸ ValuationSubring.mem_top _)
end GlobalTheory.CompanionTheory.SmallFin
