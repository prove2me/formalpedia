-- Prove2me | solution 1 for LateralTheory.E.GenPf.locSieve_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:49:03.394162+00:00
-- url     : https://prove2.me/submissions/1b1a48a2-35b6-438c-861f-29ac2184e93b

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_b9.hex_df.Thm_P2M_LateralTheory_E_GenPf_locGen__9b04e3beef4e
import Theorems.hex_0a.hex_a9.Thm_LateralTheory_E_MulPf_locPres


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
theorem _root_.solution (hR : RootPow) {q : ℕ} {j k : ℤ} (l : ℤ) {X : Scheme.{0}} (y : Sec (tw q k) X) (x x' : Sec (tw q j) X) :
    locSieve l y x x' ∈ Scheme.etaleTopology X := by
  obtain ⟨S, hS, hv⟩ := locPres y
  refine Scheme.etaleTopology.transitive hS _ (fun Y f hf => ?_)
  obtain ⟨v, hv⟩ := hv f hf
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  by_cases hne : Nonempty (Prim q Γ(Y, ⊤))
  · obtain ⟨ζ⟩ := hne
    obtain ⟨S1, hS1, h1⟩ := locGen' hR ζ (Sec.res f y)
    obtain ⟨S2, hS2, h2⟩ := locGen' hR ζ (Sec.res f x)
    obtain ⟨S3, hS3, h3⟩ := locGen' hR ζ (Sec.res f x')
    refine Scheme.etaleTopology.superset_covering ?_
      (Scheme.etaleTopology.intersection_covering hS1 (Scheme.etaleTopology.intersection_covering hS2 hS3))
    rintro Z g ⟨g1, g2, g3⟩
    obtain ⟨d, hd⟩ := h1 g g1
    obtain ⟨c, hc⟩ := h2 g g2
    obtain ⟨c', hc'⟩ := h3 g g3
    rw [← res_comp] at hd hc hc'
    refine ⟨_, _, Or.inr ⟨_, c, d, hc, hd, rfl⟩, Or.inr ⟨_, c', d, hc', hd, rfl⟩, Or.inr ⟨_, c + c', d, ?_, hd, ?_⟩⟩
    · rw [add_smul, ← hc, ← hc']
      exact map_add _ _ _
    · rw [add_mul, add_smul]
  · have hw : w = 0 := by
      ext ξ
      exact (hne ⟨ξ⟩).elim
    have hy : Sec.res f y = 0 := by
      rw [hv, hw]
      exact map_zero _
    have hm : locSieve l y x x' f := ⟨0, 0, Or.inl ⟨hy, rfl⟩, Or.inl ⟨hy, rfl⟩, Or.inl ⟨hy, add_zero _⟩⟩
    rw [Sieve.pullback_eq_top_of_mem _ hm]
    exact Scheme.etaleTopology.top_mem _
end LateralTheory.E.GenPf
