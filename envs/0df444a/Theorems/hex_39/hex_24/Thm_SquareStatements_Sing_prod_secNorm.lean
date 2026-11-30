-- Prove2me | Theorems.hex_39.hex_24.Thm_SquareStatements_Sing_prod_secNorm
-- name    : SquareStatements.Sing.prod_secNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:54:38.86633+00:00
-- url     : https://prove2.me/theorems/392429f6-5cee-5829-be9e-5b495d864802
-- title:
--   Sing: prod sec Norm
-- statement:
--   The Sing construction uses the prod sec Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/SameOrbitTrans.lean#L39-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/SameOrbitTrans.lean#L39-L78

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_2e.hex_76.Def_Development_WeilBound_CoreStatements_FlagImmersions_SumFundOnRoot
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_53.hex_8c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SameOrbitTrans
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
noncomputable section
open SquareStatements SquareStatements.Sing
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree (valAt)
open scoped ComplexOrder

theorem SquareStatements.Sing.prod_secNorm {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
    {z : Spec (CommRingCat.of ℂ) ⟶ X} (hz : GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ centre z) {w : (Σ k, J k) → ℂ}
    (hw : CoordsAt ξ y z w) {I : Type} (s : Finset I) (A : I → HermLine J) (e t : I → Ω) (μ : I → ℝ) (dy : K → ℤ)
    (hs : ∀ m, SecNorm ξ y (A m) (e m) z w (t m) (μ m)) (hμ : ∀ m, 0 < μ m) (hdy : dy = -∑ m ∈ s, (A m).a)
    (c : ∀ k, J k) (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) :
    ∃ U : ℂ, ValAt ξ z ((∏ m ∈ s, t m) * (∏ m ∈ s, e m)⁻¹ * ∏ k, y ⟨k, c k⟩ ^ dy k) U ∧
      -∑ m ∈ s, Real.log ((A m).h w) =
        ∑ m ∈ s, Real.log (μ m) - Real.log ‖U‖ + Real.log (∏ k, ‖w ⟨k, c k⟩‖ ^ dy k) := by sorry
