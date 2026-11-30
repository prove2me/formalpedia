-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.torusS_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:12.67775+00:00
-- url     : https://prove2.me/submissions/48b58c7c-9b08-40ce-a79a-c906d1ab471c

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Theorems.hex_5a.hex_db.Thm_CrystallineSemistableComparison_Pb_ra_tpow_add
import Theorems.hex_8a.hex_4d.Thm_CrystallineSemistableComparison_Pb_ra_tpow_zero
import Theorems.hex_31.hex_e5.Thm_CrystallineSemistableComparison_Pb_ra_prod_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (ht : AlgebraicIndependent K fun k => (t k : R)) (S : Finset (Fin (n + 2)))
    (hS : (0 : Fin (n + 2)) ∈ S) :
    Function.Injective (MvPolynomial.aeval (fun k => (⟨t k, t_mem_torusS t S hS k⟩ : torusS K t S)) :
      MvPolynomial (Fin (n + 1)) K →ₐ[K] torusS K t S) ∧
    ∀ a : torusS K t S, ∃ f g : MvPolynomial (Fin (n + 1)) K,
      IsUnit (MvPolynomial.aeval (fun k => (⟨t k, t_mem_torusS t S hS k⟩ : torusS K t S)) g) ∧
      a * MvPolynomial.aeval (fun k => (⟨t k, t_mem_torusS t S hS k⟩ : torusS K t S)) g =
        MvPolynomial.aeval (fun k => (⟨t k, t_mem_torusS t S hS k⟩ : torusS K t S)) f := by
  classical
  set u : Fin (n + 1) → torusS K t S := fun k => ⟨t k, t_mem_torusS t S hS k⟩ with hu
  have hval : ∀ p : MvPolynomial (Fin (n + 1)) K,
      ((MvPolynomial.aeval u p : torusS K t S) : R) = MvPolynomial.aeval (fun k => (t k : R)) p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, Subalgebra.coe_mul, hp, MvPolynomial.aeval_X]; rfl
  have hinj := algebraicIndependent_iff_injective_aeval.mp ht
  refine ⟨fun p q h => hinj (by rw [← hval, ← hval, h]), fun a => ?_⟩
  have key : ∀ x (hx : x ∈ torusS K t S), ∃ f g : MvPolynomial (Fin (n + 1)) K,
      IsUnit (MvPolynomial.aeval u g) ∧
        x * MvPolynomial.aeval (fun k => (t k : R)) g = MvPolynomial.aeval (fun k => (t k : R)) f := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      refine ⟨∏ j, MvPolynomial.X j ^ (m j).toNat, ∏ j, MvPolynomial.X j ^ (-m j).toNat, ?_, ?_⟩
      · have hmem : (fun j => -((-m j).toNat : ℤ)) ∈ expS S := by
          refine ⟨fun i hi => ?_, fun h0 => ?_⟩
          · have := hm.1 i hi
            simp only [neg_nonneg, Nat.cast_nonpos]
            omega
          · exact Finset.sum_nonpos fun i _ => by simp
        refine IsUnit.of_mul_eq_one ⟨_, tpow_mem_torusS t S _ hmem⟩ (Subtype.ext ?_)
        rw [Subalgebra.coe_mul, hval]
        simp only [map_prod, map_pow, MvPolynomial.aeval_X, Subalgebra.coe_one]
        rw [ra_prod_pow, ← ra_tpow_add]
        convert ra_tpow_zero t using 2
        ext j
        simp
      · simp only [map_prod, map_pow, MvPolynomial.aeval_X]
        rw [ra_prod_pow, ra_prod_pow, ← ra_tpow_add]
        congr 1
        ext j
        simp only [Pi.add_apply]
        omega
    | algebraMap c =>
      exact ⟨MvPolynomial.C c, 1, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨f1, g1, hg1, h1⟩ := hx
      obtain ⟨f2, g2, hg2, h2⟩ := hy
      refine ⟨f1 * g2 + f2 * g1, g1 * g2, by rw [map_mul]; exact hg1.mul hg2, ?_⟩
      simp only [map_add, map_mul]
      linear_combination (MvPolynomial.aeval (fun k => (t k : R)) g2) * h1 +
        (MvPolynomial.aeval (fun k => (t k : R)) g1) * h2
    | mul x y _ _ hx hy =>
      obtain ⟨f1, g1, hg1, h1⟩ := hx
      obtain ⟨f2, g2, hg2, h2⟩ := hy
      refine ⟨f1 * f2, g1 * g2, by rw [map_mul]; exact hg1.mul hg2, ?_⟩
      simp only [map_mul]
      linear_combination (y * MvPolynomial.aeval (fun k => (t k : R)) g2) * h1 +
        (MvPolynomial.aeval (fun k => (t k : R)) f1) * h2
  obtain ⟨f, g, hg, hfg⟩ := key a a.2
  exact ⟨f, g, hg, Subtype.ext (by rw [Subalgebra.coe_mul, hval, hval]; exact hfg)⟩
end CrystallineSemistableComparison.Pb
