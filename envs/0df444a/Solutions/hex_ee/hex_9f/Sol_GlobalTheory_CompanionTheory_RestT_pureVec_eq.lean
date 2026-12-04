-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RestT.pureVec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:43.858677+00:00
-- url     : https://prove2.me/submissions/ccd5bce0-bc7e-4864-a7d0-47cf7917374a

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Theorems.hex_6d.hex_de.Thm_GlobalTheory_CompanionTheory_RestT_pr_union_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
variable {ι G H : Type} {Γ Hs : ι → Type} [Group G] [∀ i, Group (Γ i)] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [∀ i, NormedAddCommGroup (Hs i)] [∀ i, InnerProductSpace ℂ (Hs i)]
  {a : ∀ i, Hs i → (H →L[ℂ] H)} {ξ : ∀ i, Hs i} {w : H}
variable (hc : ∀ i j, i ≠ j → ∀ y y', Commute (a i y) (a j y'))
namespace GlobalTheory.CompanionTheory.RestT
theorem _root_.solution [DecidableEq ι] (hw : ∀ i, a i (ξ i) w = w) {y : ∀ i, Hs i} (hy : Formalism.MainNotions.KudlaSiegelWeil.Restr ξ y) {s : Finset ι}
    (hs : ∀ i ∉ s, y i = ξ i) : pureVec hc ξ w y = pr hc s y w := by
  have hy' : {i | y i ≠ ξ i}.Finite := hy
  rw [pureVec, dif_pos hy']
  have hsub : hy'.toFinset ⊆ s := fun i hi => by
    by_contra hn
    exact (hy'.mem_toFinset.1 hi) (hs i hn)
  rw [← Finset.union_eq_right.2 hsub]
  convert (pr_union_apply hc hw hy'.toFinset s (y := y) fun i _ hi => ?_).symm using 3
  by_contra hn
  exact hi (hy'.mem_toFinset.2 hn)
end GlobalTheory.CompanionTheory.RestT
