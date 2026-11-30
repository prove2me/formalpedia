-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.exists_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:52:04.192227+00:00
-- url     : https://prove2.me/submissions/37ec5bbf-acf6-411b-a9ed-3efb58377b81

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_c5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGeneric
import Theorems.hex_32.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_exists_maximal_generisation
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
open Limits
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
theorem _root_.solution {W X : Scheme.{0}} (j : W ⟶ X) (hj : IsEmbedding j) {C : Type} [Finite C] (pt : C → W)
    (hinj : Function.Injective fun k => j (pt k)) (hmax : ∀ k (q : X), q ⤳ j (pt k) → q = j (pt k))
    (hall : ∀ q : X, (∀ q', q' ⤳ q → q' = q) → ∃ k, j (pt k) = q) (r : W ≅ W) :
    ∃ π : Equiv.Perm C, ∀ k, pt (π k) = r.hom (pt k) := by
  have hi : ∀ w, r.inv (r.hom w) = w := fun w => by
    rw [← Scheme.Hom.comp_apply, r.hom_inv_id]
    rfl
  have hi' : ∀ w, r.hom (r.inv w) = w := fun w => by
    rw [← Scheme.Hom.comp_apply, r.inv_hom_id]
    rfl
  have hW : ∀ k (u : W), u ⤳ pt k → u = pt k := fun k u hu =>
    hj.injective (hmax k _ (hu.map j.continuous))
  have hex : ∀ k, ∃ k', pt k' = r.hom (pt k) := by
    intro k
    obtain ⟨m, hm, hm'⟩ := exists_maximal_generisation (j (r.hom (pt k)))
    obtain ⟨k', rfl⟩ := hall m hm'
    refine ⟨k', ?_⟩
    have h1 : pt k' ⤳ r.hom (pt k) := hj.isInducing.specializes_iff.1 hm
    have h2 : r.inv (pt k') ⤳ pt k := by
      have := h1.map r.inv.continuous
      rwa [hi] at this
    have h3 := hW k _ h2
    rw [← h3, hi']
  choose π hπ using hex
  have hπi : Function.Injective π := by
    intro a b hab
    have h1 : r.hom (pt a) = r.hom (pt b) := by rw [← hπ a, ← hπ b, hab]
    have h2 : pt a = pt b := by
      have := congrArg r.inv h1
      rwa [hi, hi] at this
    exact hinj (congrArg j h2)
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπi), hπ⟩
end GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
