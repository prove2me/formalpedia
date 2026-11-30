-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:03.726719+00:00
-- url     : https://prove2.me/submissions/846983e2-6f51-48ee-b0f9-bc4651cc5bc2

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
import Definitions.hex_42.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroupStatement
import Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariantStatement
import Definitions.hex_e6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletionStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FinrankAddTwoMulOfHyperbolicPairsStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebraStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOneStatement
import Definitions.hex_02.hex_51.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIdeleNotMulNormStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Theorems.hex_31.hex_73.Thm_GlobalTheory_VolHeckeCompare_isHeckeChar_iff
import Theorems.hex_ed.hex_83.Thm_GlobalTheory_VolHeckeCompare_hasInfExp_iff
import Theorems.hex_51.hex_01.Thm_GlobalTheory_VolHeckeCompare_unramEverywhere_iff
import Theorems.hex_78.hex_79.Thm_GlobalTheory_VolHeckeCompare_isEta_iff_normGroup
import Theorems.hex_7d.hex_52.Thm_GlobalTheory_VolHeckeCompare_isEta_unique_iff
import Theorems.hex_80.hex_54.Thm_GlobalTheory_VolHeckeCompare_isEta_iff_of_index_two
import Theorems.hex_ad.hex_1f.Thm_GlobalTheory_VolHeckeCompare_resEta_iff
import Theorems.hex_13.hex_1c.Thm_GlobalTheory_VolHeckeCompare_isIsoSub_iff
import Theorems.hex_35.hex_e8.Thm_GlobalTheory_VolHeckeCompare_isWittLower_iff
import Theorems.hex_b2.hex_08.Thm_GlobalTheory_VolHeckeCompare_isVolMeasG_iff
import Theorems.hex_f5.hex_5f.Thm_GlobalTheory_VolHeckeCompare_isVolPair_iff
import Theorems.hex_f2.hex_6d.Thm_GlobalTheory_VolHeckeCompare_volumeTie_iff_at
import Theorems.hex_47.hex_93.Thm_GlobalTheory_VolHeckeCompare_volTieG_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.VolHeckeCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolHeckeCompare
theorem _root_.solution (D : D7) :
    (AE D = UnitaryVolumePairs.AE D ∧ infPart D = UnitaryVolumePairs.infPart D ∧ finPart D = UnitaryVolumePairs.finPart D ∧ idF D = UnitaryVolumePairs.resF D ∧
      intAE D = UnitaryVolumePairs.intAfE D) ∧
    (∀ χ : (AE D)ˣ →* Circle, (IsHeckeChar D χ ↔ χ ∈ UnitaryVolumePairs.HeckeChar D) ∧
      (∀ τ a, HasInfExp D χ τ a ↔ UnitaryVolumePairs.HasExponent χ τ a) ∧
      (UnramEverywhere D χ ↔ UnitaryVolumePairs.IsUnramified χ) ∧
      ∀ n, ResEta D χ n ↔ UnitaryVolumePairs.RestrictsToEtaPow χ n) ∧
    (∀ η : (AF D.host.F)ˣ →* Circle, (IsEta D η ↔ UnitaryVolumePairs.normGroup D ≤ η.ker ∧ η ≠ 1) ∧
      ((IsEta D η ∧ ∀ η', IsEta D η' → η' = η) ↔ ∀ a, (η a : ℂ) = UnitaryVolumePairs.eta D a) ∧
      ((UnitaryVolumePairs.normGroup D).index = 2 → (IsEta D η ↔ ∀ a, (η a : ℂ) = UnitaryVolumePairs.eta D a))) ∧
    (∀ (V : HSp D) (i : ℕ) (C : Matrix (Fin V.rank) (Fin i) D.host.E), IsIsoSub V C ↔
      LinearIndependent D.host.E (colVec V C) ∧ ∀ a b, V.hD (colVec V C a) (colVec V C b) = 0) ∧
    (∀ (V V' : HSp D) (i : ℕ), IsWittLower V V' i ↔ UnitaryVolumePairs.IsMinusHyp V i V') ∧
    (∀ (V : HSp D) (P Q : ℕ) (μ : Measure (GA D V)),
      (P + Q = V.rank ∧ IsVolMeasG D V (fun _ => P) (fun _ => Q) μ ↔ UnitaryVolumePairs.IsVolMeasure V P Q μ) ∧
      (UnitaryVolumePairs.IsOfKind V P Q → ∀ 𝓕, IsVolPair D V μ 𝓕 ↔ UnitaryVolumePairs.IsVolPair V P Q μ 𝓕)) ∧
    ((∀ W : HSp D, W.SigOK → (∃ s, ∀ τ, W.sig τ = s) → VolTieAt D W) ↔ UnitaryVolumePairs.VolumeTie D) ∧
    (VolTieG D ↔
      UnitaryVolumePairs.VolumeTie D ∧ ∀ W : HSp D, W.SigOK → (¬ ∃ s, ∀ τ, W.sig τ = s) → VolTieAt D W) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun χ => ⟨isHeckeChar_iff D χ, hasInfExp_iff D χ, unramEverywhere_iff D χ, resEta_iff D χ⟩,
    fun η => ⟨isEta_iff_normGroup D η, isEta_unique_iff D η, fun h => isEta_iff_of_index_two D h η⟩,
    fun V _ C => isIsoSub_iff V C, isWittLower_iff,
    fun V P Q μ => ⟨isVolMeasG_iff V P Q μ, fun h 𝓕 => isVolPair_iff h μ 𝓕⟩,
    volumeTie_iff_at D, volTieG_iff D⟩
end GlobalTheory.VolHeckeCompare
