-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RestT.pr_insert_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:53.156138+00:00
-- url     : https://prove2.me/submissions/81c83299-a912-424b-9a72-a120c7c8b861

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Theorems.hex_b4.hex_0c.Thm_GlobalTheory_CompanionTheory_RestT_pr_insert
import Theorems.hex_44.hex_95.Thm_GlobalTheory_CompanionTheory_RestT_commute_pr
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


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
theorem _root_.solution [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) {y : ∀ i, Hs i} (hy : y i = ξ i)
    (hw : a i (ξ i) w = w) : pr hc (insert i s) y w = pr hc s y w := by
  have h := commute_pr hc (C := a i (y i)) (s := s) (y := y) fun j hj =>
    hc i j (fun e => hi (e ▸ hj)) _ _
  rw [pr_insert hc hi, h.eq, ContinuousLinearMap.mul_apply, hy, hw]
end GlobalTheory.CompanionTheory.RestT
