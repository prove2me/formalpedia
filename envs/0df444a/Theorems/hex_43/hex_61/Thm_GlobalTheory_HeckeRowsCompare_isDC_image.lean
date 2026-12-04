-- Prove2me | Theorems.hex_43.hex_61.Thm_GlobalTheory_HeckeRowsCompare_isDC_image
-- name    : GlobalTheory.HeckeRowsCompare.isDC_image
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:23:53.804121+00:00
-- url     : https://prove2.me/theorems/4361e70a-38cd-5158-90a7-fcdaca28f4b9
-- title:
--   Hecke Rows Compare: is DC image
-- statement:
--   The Hecke Rows Compare construction uses the is DC image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsPrimeIdemOfInert.lean#L67-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsPrimeIdemOfInert.lean#L67-L99

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.HeckeRowsCompare.isDC_image {H G : Type} [Group H] [Group G] [DecidableEq G] (φ : H →* G) (N : Subgroup H) {J L : Subgroup G}
    (hs : GlobalTheory.HkB.LocSplit J L) (K : Set H) (hi : ∀ g ∈ N, φ g = 1 → g = 1) (hKN : ∀ k ∈ K, k ∈ N) (h1 : (1 : H) ∈ K)
    (hKJ : ∀ k ∈ K, φ k ∈ J) (hJK : ∀ y ∈ J, y ∈ L → ∃ k ∈ K, φ k = y) {g : H} (hg : φ g ∈ L) {R : Finset H}
    (hL : ∀ γ ∈ R, φ γ ∈ L) (hR1 : ∀ γ ∈ R, γ ∈ N ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, γ = k₁ * g * k₂)
    (hR2 : ∀ x, (∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * g * k₂) → ∃! γ, γ ∈ R ∧ γ⁻¹ * x ∈ K) :
    Bridge.IsDC J (φ g) (R.image φ) := by sorry
