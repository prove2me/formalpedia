-- Prove2me | Theorems.hex_2e.hex_72.Thm_GlobalTheory_SphericalOps_local_data
-- name    : GlobalTheory.SphericalOps.local_data
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:57:44.098739+00:00
-- url     : https://prove2.me/theorems/2e72a79d-6fdf-5b14-acfb-daadc47f95dd
-- title:
--   Spherical Ops: local data
-- statement:
--   The Spherical Ops construction uses the local data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IdemOfIsPrimeIdem.lean#L216-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IdemOfIsPrimeIdem.lean#L216-L250

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_88.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegrableOnFundamentalDomainMulRight
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabelStatement
import Definitions.hex_9c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMulStatement
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHyperspecialDoubleCosetOfElementaryDivisorStatement
import Definitions.hex_c3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsInvHeckeElementSplitPlaceStatement
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphericalOps
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
  {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
open Formalism.IndefR.Bridge
variable {J L : Subgroup (GA D V)} {P : HeightOneSpectrum (𝓞 D.host.E)} {e f : Formalism.L2.Theta.AE D}

theorem GlobalTheory.SphericalOps.local_data (hu : RealUnif P) (h : IsPrimeIdem P e f) (hL : ∀ g, g ∈ L ↔ SuppF V f g)
    (hJ : ∀ g, SuppF V f g → (g ∈ (J : Set (GA D V)) ↔ g ∈ KsphC V ∅)) :
    (∃ ι : GA D V → GA D V, (∀ g ∈ L, ι g ∈ L) ∧ (∀ x ∈ L, ∀ y ∈ L, ι (x * y) = ι y * ι x) ∧
      (∀ x ∈ L, ι (ι x) = x) ∧ (∀ k ∈ (J ⊓ L) ⊓ L, ι k ∈ J ⊓ L) ∧
      ∀ g ∈ L, ∃ a ∈ (J ⊓ L) ⊓ L, ∃ b ∈ (J ⊓ L) ⊓ L, ι g = a * g * b) ∧
    (∀ g, SuppF V f g → ∃ R : Finset (GA D V), (∀ γ ∈ R, SuppF V f γ) ∧
      IsCosetRep V {k | k ∈ (J : Set (GA D V)) ∧ SuppF V f k} g R) ∧
    ∀ (ϖ ϖ' : 𝓞 D.host.E) (d : List ℤ) (g g' : GA D V), ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 → ϖ' ∈ P.asIdeal →
      ϖ' ∉ P.asIdeal ^ 2 → d.Pairwise (fun a b => b ≤ a) → SuppF V f g → SuppF V f g' →
      DivAt V e (ϖ : D.host.E) d g → DivAt V e (ϖ' : D.host.E) d g' →
      ∃ k₁ k₂ : (J ⊓ L : Subgroup (GA D V)), g' = (k₁ : GA D V) * g * k₂ := by sorry
