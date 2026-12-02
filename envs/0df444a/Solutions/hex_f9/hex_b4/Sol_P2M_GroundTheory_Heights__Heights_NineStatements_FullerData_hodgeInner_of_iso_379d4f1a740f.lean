-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeInner_of_iso_379d4f1a740f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:39.221435+00:00
-- url     : https://prove2.me/submissions/f88ab57b-52f5-4bf8-9ea5-1f4b49811582

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Theorems.hex_94.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_hodge_term_of_iso_e4dda5729cae

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexConjugate ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
namespace GroundTheory.Heights₂.Heights.NineStatements.FullerData
theorem _root_.solution {z : (Σ k, ι k) → ℂ} (hz : z ∈ D.Xo) {I : Submodule (𝓞 Em) (Fin D.N → Em)}
    (hI : D.herm.IsIso I) {x y : Fin D.N → Em} (hx : x ∈ I) (hy : y ∈ I) :
    D.hodgeInner z x y = ∑ τ, 2 * (∑ c, conj (D.herm.lieComp (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ x c) *
      D.herm.lieComp (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ y c).re := by
  unfold hodgeInner
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact D.herm.hodge_term_of_iso _ τ (D.per_witt z hz τ) (hI x hx y hy)
end GroundTheory.Heights₂.Heights.NineStatements.FullerData
