-- Prove2me | Theorems.hex_2a.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_exists_denominator
-- name    : GlobalTheory.CompanionTheory.Ar.SncRefine.exists_denominator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:10:03.257713+00:00
-- url     : https://prove2.me/theorems/2a955e78-6aa2-5bca-8af9-ab103bf09a4c
-- title:
--   Snc Refine: exists denominator
-- statement:
--   The Snc Refine construction uses the exists denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelReindexedCoords.lean#L163-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelReindexedCoords.lean#L163-L273

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b2.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoords
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncRefine

theorem GlobalTheory.CompanionTheory.Ar.SncRefine.exists_denominator {X X' : Scheme.{0}} {Ω : Type} [Field Ω] [CharZero Ω]
    {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω) ⟶ X'} (g : X' ⟶ X)
    {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
    {K' : Type} [Fintype K'] {J' : K' → Type} {y' : (Σ k, J' k) → Ω}
    (bk : K → K') (bx : ∀ k, J k ≃ J' (bk k))
    (hspec : ∀ q : X, genPt ξ ⤳ q)
    (tie : CoordTie ℤ ξ (seg y)) (tie' : CoordTie ℤ ξ' (seg y'))
    (hy : ∀ k a, y' ⟨bk k, bx k a⟩ = y ⟨k, a⟩)
    (hreg : ∀ q' : Cpt ξ', (∀ r : ℕ, r.Prime → ¬ InFibre ξ' r q') → ∀ h : genPt ξ ⤳ g q'.1,
      regAt ξ' q' = regAt ξ ⟨g q'.1, h⟩)
    (c' : (k : K') → J' k) (hc' : ∀ k, y' ⟨k, c' k⟩ ≠ 0) (c : (k : K) → J k)
    (hcc : ∀ k, bx k (c k) = c' (bk k))
    {f : Ω} (hf : f ∈ Algebra.adjoin ℚ (Set.range (bratio y c))) (hf0 : f ≠ 0)
    {S S' : Subalgebra ℚ Ω} (hS : S = Algebra.adjoin ℚ (insert f⁻¹ (Set.range (bratio y c))))
    (hS' : S' = Algebra.adjoin ℚ (insert f⁻¹ (Set.range (bratio y' c')))) (hle : S ≤ S')
    (q : Ideal S') (hq : q.IsPrime) (t : S') :
    ∃ u v : S, Subalgebra.inclusion hle u ∉ q ∧ (v : Ω) = (u : Ω) * t := by sorry
