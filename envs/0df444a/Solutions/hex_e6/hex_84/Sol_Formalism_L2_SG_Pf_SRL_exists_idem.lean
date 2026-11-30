-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SRL.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:17.069801+00:00
-- url     : https://prove2.me/submissions/27160b21-7407-490d-8d68-899e8f4a1460

import Mathlib
import Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SRL
open Matrix Module
variable {R : Type*} [CommRing R] {n : ℕ}
namespace Formalism.L2.SG.Pf.SRL
theorem _root_.solution (S : Finset (Ideal R)) (hS : ∀ m ∈ S, m.IsMaximal) (m : Ideal R) (hm : m ∈ S) :
    ∃ e : R, e - 1 ∈ m ∧ ∀ m' ∈ S, m' ≠ m → e ∈ m' := by
  classical
  have hb : ∀ m' ∈ S, m' ≠ m → ∃ b, b ∈ m' ∧ b - 1 ∈ m := by
    intro m' hm' hne
    have h1 : (1 : R) ∈ m ⊔ m' := by
      rw [Ideal.IsMaximal.coprime_of_ne (hS m hm) (hS m' hm') (Ne.symm hne)]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
    refine ⟨b, hb, ?_⟩
    rw [show b - 1 = -a by rw [← hab]; ring]
    exact m.neg_mem ha
  choose! b hbm hb1 using hb
  refine ⟨∏ m' ∈ S.erase m, b m', ?_, ?_⟩
  · rw [← Ideal.Quotient.eq, map_prod, map_one]
    apply Finset.prod_eq_one
    intro m' hm'
    rw [Finset.mem_erase] at hm'
    rw [Ideal.Quotient.eq.2 (hb1 m' hm'.2 hm'.1), map_one]
  · intro m' hm' hne
    rw [← Finset.mul_prod_erase (S.erase m) b (Finset.mem_erase.2 ⟨hne, hm'⟩)]
    exact Ideal.mul_mem_right _ _ (hbm m' hm' hne)
end Formalism.L2.SG.Pf.SRL
