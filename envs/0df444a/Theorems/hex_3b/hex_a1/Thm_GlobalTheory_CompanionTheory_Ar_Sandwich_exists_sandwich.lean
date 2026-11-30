-- Prove2me | Theorems.hex_3b.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_sandwich
-- name    : GlobalTheory.CompanionTheory.Ar.Sandwich.exists_sandwich
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:15.689429+00:00
-- url     : https://prove2.me/theorems/3ba1cd50-1d98-4a7b-b1df-082da572e6e6
-- title:
--   Sandwich: exists sandwich
-- statement:
--   The Sandwich construction uses the exists sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagLabelBasesExist.lean#L265-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagLabelBasesExist.lean#L265-L366

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmoothStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Sandwich.exists_sandwich {Li : Type} [AddCommGroup Li] [Module Ω Li] (L Vb : Lat ξ Li) (U : X.Opens)
    (hU : IsAffineOpen U) (hall : ∀ x ∈ U, genPt ξ ⤳ x) (hg : genPt ξ ∈ U) (N : ℕ) (hN : (N : Ω) ≠ 0) {r g : ℕ}
    (b : Fin r → Li) (c : Fin g → Li) (hb : LinearIndependent Ω b) (hc : LinearIndependent Ω c)
    (hcs : Submodule.span Ω (Set.range c) = ⊤)
    (hbf : ∀ q : Cpt ξ, q.1 ∈ U → Vb q = Submodule.span (regAt ξ q) (Set.range b))
    (hcf : ∀ q : Cpt ξ, q.1 ∈ U → L q = Submodule.span (regAt ξ q) (Set.range c))
    (T : Li →ₗ[Ω] Li) (D : ℕ) (hD : (D : Ω) ≠ 0) (hTb : ∀ j, T (b j) = (D : Ω) • b j)
    (hsub : ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q N → ∀ e ∈ Vb q, e ∈ L q)
    (hT : ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q N → ∀ e ∈ L q, T e ∈ Vb q) :
    ∃ (m : ℕ) (π : Fin r → Module.Dual Ω Li), 0 < m ∧ (∀ i j, π i (b j) = if i = j then 1 else 0) ∧
      ∀ q : Cpt ξ, q.1 ∈ U → (∀ i, (m : Ω) • b i ∈ L q) ∧ ∀ i, ∀ e ∈ L q, (m : Ω) * π i e ∈ regAt ξ q := by sorry
