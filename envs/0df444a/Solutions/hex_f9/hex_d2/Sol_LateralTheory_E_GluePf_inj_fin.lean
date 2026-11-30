-- Prove2me | solution 1 for LateralTheory.E.GluePf.inj_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:46:43.237345+00:00
-- url     : https://prove2.me/submissions/8664e2e7-0eaa-4c54-81a4-d376d6d2610d

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
import Theorems.hex_c8.hex_36.Thm_LateralTheory_E_GluePf_ht_sub
import Theorems.hex_90.hex_65.Thm_P2M_LateralTheory_E_GluePf_mem___358f7aa7498a
import Theorems.hex_66.hex_e4.Thm_LateralTheory_E_GluePf_vanish_of_range
import Theorems.hex_5d.hex_30.Thm_P2M_LateralTheory_E_GluePf_two_inj__0687fce948c6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf
namespace LateralTheory.E.GluePf
theorem _root_.solution (hM : MV) (H : Hyp) (q : ℕ) (i n : ℤ) : ∀ (k : ℕ) {X : Scheme.{0}} (O : Fin k → X.Opens),
    (∀ j, IsClosed (O j : Set X)) → (∀ p : X, ∃ j, p ∈ O j) → ∀ x : Ht q (sch.obj X) n i,
    (∀ j, pull _ (sch.map (O j).ι) _ _ x = 0) → x = 0 := by
  intro k
  induction k with
  | zero =>
    intro X O _ hc x _
    have : IsEmpty X := ⟨fun p => (hc p).elim fun j _ => j.elim0⟩
    have := ht_sub H q i n X
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro X O hO hc x hx
    let A := O (Fin.last k)
    let C := cmp A (hO _)
    refine two_inj' hM H q i A C (fun p h1 h2 => h2 h1) (fun p => by by_cases h : p ∈ A; exacts [Or.inl h, Or.inr h]) n x
      (hx _) ?_
    refine ih (fun j => C.ι ⁻¹ᵁ O j.castSucc) (fun j => (hO _).preimage C.ι.continuous) ?_ _ ?_
    · intro p
      obtain ⟨j, hj⟩ := hc (C.ι p)
      have hpc := mem_ι C p
      cases j using Fin.lastCases with
      | last => exact absurd hj hpc
      | cast j' => exact ⟨j', hj⟩
    · intro j
      rw [← pull_comp, ← CategoryTheory.Functor.map_comp]
      refine vanish_of_range (O j.castSucc).ι _ ?_ n x (hx _)
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact mem_ι _ p
end LateralTheory.E.GluePf
