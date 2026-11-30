-- Prove2me | Theorems.hex_06.hex_5f.Thm_SheetDecomposition_Cov_cover
-- name    : SheetDecomposition.Cov.cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:08:02.758985+00:00
-- url     : https://prove2.me/theorems/065f4752-befc-5d9c-bf50-9d8005ef8e33
-- title:
--   Cov: cover
-- statement:
--   The Cov construction uses the cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRoots.lean#L111-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRoots.lean#L111-L244

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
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
open SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar CovSch CovAlg
open SheetDecomposition.Cov
variable {X Y : Scheme.{0}} {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {ξ : Sp Ω ⟶ X} {ξ₀ : Sp Ω₀ ⟶ Y} {f : X ⟶ Y}
  {fn : Ω₀ →+* Ω}

theorem SheetDecomposition.Cov.cover {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} [CharZero Ω]
    [IsLocallyNoetherian Y] (T : CoordTie ℤ ξ fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)
    (hall : ∀ q : X, genPt ξ ⤳ q) (hn : IsNormalScheme X) (hξ₀ : IsCptGen ξ₀) (hdom : ξ ≫ f = spMap fn ≫ ξ₀)
    (d : ℕ) (hd : 0 < d) (hfin : letI := fn.toAlgebra; Module.finrank Ω₀ Ω = d) :
    ∃ (U : Y.Opens) (a : Fin d → Γ(Y, U)) (cf : (Σ k, J k) → Fin d → Γ(Y, U)), centre ξ₀ ∈ U ∧
      ∀ (p : Sp ℂ ⟶ Y) (hp : centre p ∈ U), (monicOf fun i => val p U hp (a i)).Separable ∧
        (∀ θ, (monicOf fun i => val p U hp (a i)).IsRoot θ → ∃ z : Sp ℂ ⟶ X, z ≫ f = p ∧
          CoordsAt ξ y z fun s => ∑ i, val p U hp (cf s i) * θ ^ (i : ℕ)) ∧
        (∀ z : Sp ℂ ⟶ X, z ≫ f = p → ∃ θ, (monicOf fun i => val p U hp (a i)).IsRoot θ ∧
          CoordsAt ξ y z fun s => ∑ i, val p U hp (cf s i) * θ ^ (i : ℕ)) ∧
        ∀ θ θ' (z : Sp ℂ ⟶ X), (monicOf fun i => val p U hp (a i)).IsRoot θ →
          (monicOf fun i => val p U hp (a i)).IsRoot θ' →
          (CoordsAt ξ y z fun s => ∑ i, val p U hp (cf s i) * θ ^ (i : ℕ)) →
          (CoordsAt ξ y z fun s => ∑ i, val p U hp (cf s i) * θ' ^ (i : ℕ)) → θ = θ' := by sorry
