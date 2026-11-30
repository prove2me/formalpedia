-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_DifferentLatIndex_proof_bbdbdc22e1db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:28:23.65625+00:00
-- url     : https://prove2.me/submissions/ccbcbdb6-7c58-4e17-b091-a6176f42cefb

import Mathlib
import Definitions.hex_21.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DifferentLatIndex
import Definitions.hex_5d.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PTorusIndex
import Definitions.hex_fa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatStep
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Theorems.hex_40.hex_04.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_genIndex_eq_of_le_2ae9cad02e92
import Theorems.hex_ae.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_absNorm_extDifferent_0c7e900f3013
import Theorems.hex_23.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_mono_accea5f987c0
import Theorems.hex_b5.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_relIndex_le_32bd997706cb
import Theorems.hex_0d.hex_76.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_span_0ace4e4864cf
import Theorems.hex_7f.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_fg_of_isNzFamily_3a8f58cd1349
import Theorems.hex_1c.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_relIndex_39125d0b4bb4
import Theorems.hex_eb.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_smul_6b3ad8be0b40
import Theorems.hex_51.hex_55.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_top_697031de73c8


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
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace DifferentLatIndex
theorem _root_.solution : DifferentLatIndex.Statement := by
  intro Em _ _ K _ _ N I ρ v hv s
  let _ : Algebra Em K := s.toAlgebra
  have hIfg : I.FG := fg_of_isNzFamily hv
  obtain ⟨_, hvI, hli, hm⟩ := hv
  set J0 := Submodule.span (𝓞 Em) (Set.range v) with hJ0
  set m := familyIndex I v with hmdef
  have hm' : J0.toAddSubgroup.relIndex I.toAddSubgroup = m := rfl
  rw [hm'] at hm
  set e := Module.finrank Em K with he
  have hdeg : Module.finrank ℚ K = Module.finrank ℚ Em * e := (Module.finrank_mul_finrank ℚ Em K).symm
  have hnE : Module.finrank ℚ Em ≠ 0 := Module.finrank_pos.ne'

  have hE : LinearIndependent Em v := (LinearIndependent.iff_fractionRing (𝓞 Em) Em).1 hli
  have hmE : (m : Em) ≠ 0 := by exact_mod_cast hm
  let w : Fin ρ → Fin N → Em := fun a => (m : Em)⁻¹ • v a
  have hw : LinearIndependent Em w :=
    hE.units_smul (fun _ => Units.mk0 ((m : Em)⁻¹) (inv_ne_zero hmE))
  have hvK : LinearIndependent K (fun a i => s (v a i)) :=
    (linearIndependent_algebraMap_comp_iff (R := Em) (S := K)).2 hE
  have hwK : LinearIndependent K (fun a i => s (w a i)) :=
    (linearIndependent_algebraMap_comp_iff (R := Em) (S := K)).2 hw

  have hvw : v = fun a => (m : 𝓞 Em) • w a := by
    funext a i
    simp [w, Algebra.smul_def, hmE]
  have hmK : (m : K) ≠ 0 := by exact_mod_cast hm
  have hsvw : (fun a i => s (v a i)) = fun a => (m : 𝓞 K) • fun i => s (w a i) := by
    funext a i
    simp [w, Algebra.smul_def, hmK]
  set B := Submodule.span (𝓞 Em) (Set.range w) with hB
  have hJ0_eq : J0 = idealLat w (Ideal.span {(m : 𝓞 Em)}) := by
    rw [hJ0, ← idealLat_top, hvw, idealLat_smul, Ideal.mul_top]
  have hB_eq : B = idealLat w ⊤ := (idealLat_top w).symm
  have hXJ0 : diffLat s J0 = idealLat (fun a i => s (v a i)) (extDifferent s) := diffLat_span s v
  have hXJ0' : diffLat s J0 = idealLat (fun a i => s (w a i)) (Ideal.span {(m : 𝓞 K)} * extDifferent s) := by
    rw [hXJ0, hsvw, idealLat_smul]
  have hXB : diffLat s B = idealLat (fun a i => s (w a i)) (extDifferent s) := diffLat_span s w
  have hF : familyLat s v = idealLat (fun a i => s (v a i)) ⊤ := (idealLat_top _).symm

  have hD : Ideal.absNorm (extDifferent s) = (discr Em).natAbs ^ e := absNorm_extDifferent s
  have hDne : Ideal.absNorm (extDifferent s) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact extDifferent_ne_bot s
  have iF : (diffLat s J0).toAddSubgroup.relIndex (familyLat s v).toAddSubgroup =
      Ideal.absNorm (extDifferent s) ^ ρ := by
    have h := idealLat_relIndex hvK (le_top : extDifferent s ≤ ⊤)
    rw [Ideal.absNorm_top, one_pow, mul_one] at h
    rw [hXJ0, hF, h]
  have iB : J0.toAddSubgroup.relIndex B.toAddSubgroup = (m ^ Module.finrank ℚ Em) ^ ρ := by
    have h := idealLat_relIndex hw (le_top : Ideal.span {(m : 𝓞 Em)} ≤ ⊤)
    rw [Ideal.absNorm_top, one_pow, mul_one, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
    rw [hJ0_eq, hB_eq, h]
  have iXB : (diffLat s J0).toAddSubgroup.relIndex (diffLat s B).toAddSubgroup =
      (m ^ Module.finrank ℚ K) ^ ρ := by
    have h := idealLat_relIndex hwK (Ideal.mul_le_right : Ideal.span {(m : 𝓞 K)} * extDifferent s ≤ extDifferent s)
    rw [map_mul, mul_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
    rw [hXJ0', hXB]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hDne) ρ) h

  have hJ0I : J0 ≤ I := Submodule.span_le.2 (Set.range_subset_iff.2 hvI)
  have hIB : I ≤ B := by
    intro u hu
    have hmu : m • u ∈ J0 := by
      have h := AddSubgroup.nsmul_index_mem (J0.toAddSubgroup.addSubgroupOf I.toAddSubgroup) ⟨u, hu⟩
      rw [AddSubgroup.mem_addSubgroupOf] at h
      exact h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 Em)).1 hmu
    refine (Submodule.mem_span_range_iff_exists_fun (𝓞 Em)).2 ⟨c, ?_⟩
    have : ∑ a, c a • w a = (m : Em)⁻¹ • ∑ a, c a • v a := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [w]
      rw [smul_comm]
    rw [this, hc, ← Nat.cast_smul_eq_nsmul Em, inv_smul_smul₀ hmE]
  have hBfg : B.FG := Submodule.fg_span (Set.finite_range w)

  have hmulB := AddSubgroup.relIndex_mul_relIndex J0.toAddSubgroup I.toAddSubgroup B.toAddSubgroup hJ0I hIB
  have hmulX := AddSubgroup.relIndex_mul_relIndex (diffLat s J0).toAddSubgroup (diffLat s I).toAddSubgroup
    (diffLat s B).toAddSubgroup (diffLat_mono s hJ0I) (diffLat_mono s hIB)
  have hIBne : I.toAddSubgroup.relIndex B.toAddSubgroup ≠ 0 := by
    intro h
    rw [h, mul_zero, iB] at hmulB
    exact pow_ne_zero _ (pow_ne_zero _ hm) hmulB.symm
  have hX1 := diffLat_relIndex_le s hJ0I hIfg (by rw [hm']; exact hm)
  have hX2 := diffLat_relIndex_le s hIB hBfg hIBne
  change _ ≤ _ ^ e at hX1 hX2
  have hprod : (diffLat s J0).toAddSubgroup.relIndex (diffLat s I).toAddSubgroup *
      (diffLat s I).toAddSubgroup.relIndex (diffLat s B).toAddSubgroup =
      (J0.toAddSubgroup.relIndex I.toAddSubgroup) ^ e * (I.toAddSubgroup.relIndex B.toAddSubgroup) ^ e := by
    rw [hmulX, iXB, ← mul_pow, hmulB, iB, hdeg, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have hBpos : 0 < (I.toAddSubgroup.relIndex B.toAddSubgroup) ^ e := pow_pos (Nat.pos_of_ne_zero hIBne) e
  have iXI : (diffLat s J0).toAddSubgroup.relIndex (diffLat s I).toAddSubgroup = m ^ e := by
    rw [← hm']
    rcases lt_or_eq_of_le hX1 with hlt | heq
    · exact absurd hprod (ne_of_lt (Nat.mul_lt_mul_of_lt_of_le hlt hX2 hBpos))
    · exact heq

  have hWQ : diffLat s J0 ≤ familyLat s v := by
    rw [hXJ0, hF]
    exact Submodule.map_mono (fun c _ => Submodule.mem_pi.2 fun i _ => Submodule.mem_top)
  rw [genIndex_eq_of_le (diffLat_mono s hJ0I) hWQ (by rw [iF]; exact pow_ne_zero _ hDne), iXI, iF, hD]
  have hexp : (Module.finrank ℚ K : ℝ) / Module.finrank ℚ Em = (e : ℝ) := by
    rw [hdeg, Nat.cast_mul]
    field_simp
  rw [hexp, Real.rpow_natCast, div_pow]
  have habs : ((discr Em).natAbs : ℝ) = |(discr Em : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  push_cast
  rw [habs]
  ring
end DifferentLatIndex
end GroundTheory.Heights₂.Heights.NineStatements
