-- Prove2me | solution 1 for LateralTheory.E.NormPf.FFPf.algClosed_of_aic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:01:16.489416+00:00
-- url     : https://prove2.me/submissions/bddc7270-6f06-40a0-b371-80e486ecc56c

import Definitions.hex_df.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization
import Definitions.hex_36.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AlgClosedOfAic
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.FFPf
namespace LateralTheory.E.NormPf.FFPf
theorem _root_.solution (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (h : GlobalTheory.EtC.AIC R) : IsAlgClosed K := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hd : 0 < p.natDegree := Irreducible.natDegree_pos hirr
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((Finset.range (p.natDegree + 1)).image p.coeff)
  set d : K := algebraMap R K b with hdd
  have hd0 : d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hint : ∀ i, ∃ r : R, algebraMap R K r = p.coeff i * d := by
    intro i
    by_cases hi : i ≤ p.natDegree
    · obtain ⟨r, hr⟩ := hb (p.coeff i) (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
      refine ⟨r, ?_⟩
      rw [hr, Algebra.smul_def, mul_comm]
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp⟩
  have hl : scaleRoots p d ∈ lifts (algebraMap R K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    by_cases hi : i < p.natDegree
    · obtain ⟨r, hr⟩ := hint i
      refine ⟨r * b ^ (p.natDegree - i - 1), ?_⟩
      rw [map_mul, map_pow, hr, ← hdd, mul_assoc, ← pow_succ']
      congr 2
      omega
    · by_cases he : i = p.natDegree
      · subst he; exact ⟨1, by rw [hp.coeff_natDegree]; simp⟩
      · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp⟩
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_degree_eq_and_monic hl ((monic_scaleRoots_iff d).mpr hp)
  have hqn : 0 < q.natDegree := by
    rw [natDegree_eq_of_degree_eq hqd, natDegree_scaleRoots]; exact hd
  obtain ⟨r, hr⟩ := h q hqm hqn
  refine ⟨algebraMap R K r / d, ?_⟩
  have e1 := scaleRoots_eval₂_mul (p := p) (RingHom.id K) (algebraMap R K r / d) d
  simp only [RingHom.id_apply, eval₂_id] at e1
  rw [mul_div_cancel₀ _ hd0, ← hq, Polynomial.eval_map, eval₂_at_apply, hr, map_zero] at e1
  exact (mul_eq_zero.mp e1.symm).resolve_left (pow_ne_zero _ hd0)
end LateralTheory.E.NormPf.FFPf
