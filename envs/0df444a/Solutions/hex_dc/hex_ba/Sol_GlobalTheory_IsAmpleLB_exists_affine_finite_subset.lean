-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.exists_affine_finite_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:19.736536+00:00
-- url     : https://prove2.me/submissions/e28a60be-4753-48d2-9d65-af254c756d24

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_1a.hex_eb.Thm_GlobalTheory_exists_finite_subset_le_of_basis
import Theorems.hex_a4.hex_60.Thm_GlobalTheory_nonzeroLocus_add_le
import Theorems.hex_18.hex_d2.Thm_GlobalTheory_nonzeroLocus_le_add_sup
import Theorems.hex_34.hex_2d.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_add
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_Cartier_IsRegularSec_secPow
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_nonzeroLocus_secPow
import Theorems.hex_d5.hex_87.Thm_GlobalTheory_nonzeroLocus_secZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
variable {X : Scheme.{0}} {L M : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) {S : Set X} (hS : S.Finite)
    {U : X.Opens} (hU : S ⊆ U) : ∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec,
      S ⊆ nonzeroLocus s ∧ nonzeroLocus s ≤ U ∧ IsAffineOpen (nonzeroLocus s) := by
  obtain ⟨_, ⟨n, hn, s, rfl, ha⟩, h₁, h₂⟩ := exists_finite_subset_le_of_basis
    (fun A : X.Opens => ∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec, nonzeroLocus s = A ∧ IsAffineOpen A)
    ⟨1, le_rfl, _, nonzeroLocus_secZero, isAffineOpen_bot X⟩
    (fun x U hx => by
      obtain ⟨n, hn, s, h₁, h₂, h₃⟩ := h.exists_affine_le hx
      exact ⟨_, ⟨n, hn, s, rfl, h₃⟩, h₁, h₂⟩)
    (by
      rintro _ _ ⟨m, hm, s, rfl, hs⟩ ⟨n, hn, t, rfl, ht⟩
      obtain ⟨s', e₁⟩ : ∃ s' : (lbPow L (m * n)).Sec, nonzeroLocus s' = nonzeroLocus s :=
        ⟨secPow s n, nonzeroLocus_secPow s hn⟩
      obtain ⟨t', e₂⟩ : ∃ t' : (lbPow L (m * n)).Sec, nonzeroLocus t' = nonzeroLocus t :=
        ⟨secCast (Nat.mul_comm n m) (secPow t m), nonzeroLocus_secPow t hm⟩
      rw [← e₁] at hs ⊢
      rw [← e₂] at ht ⊢
      exact ⟨_, ⟨m * n, Nat.mul_pos hm hn, s' + t', rfl, isAffineOpen_nonzeroLocus_add hs ht⟩,
        nonzeroLocus_add_le _ _, nonzeroLocus_le_add_sup _ _,
        add_comm t' s' ▸ nonzeroLocus_le_add_sup t' s'⟩) hS hU
  exact ⟨n, hn, s, h₁, h₂, ha⟩
end IsAmpleLB
end GlobalTheory
