-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcResidueExists_proof_b916434140ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:55:16.991138+00:00
-- url     : https://prove2.me/submissions/eb4b9eeb-b889-4033-8851-219d414ea659

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Theorems.hex_a4.hex_70.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_exists_mem_not_mem_f0a55571a1ed
import Theorems.hex_f0.hex_93.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_annIdeal_isMaximal_04f4b1c38a41
import Theorems.hex_c7.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalResidueExists_rhoDual_eq_a570889ed6f6
import Theorems.hex_ad.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_DualEmbBijective_proof_80ddea4cacea
import Theorems.hex_71.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b
import Theorems.hex_3d.hex_49.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegree_proof_50aef93bcde5
import Theorems.hex_2f.hex_59.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcGeoFirst_proof_0677421db121
import Theorems.hex_b4.hex_21.Thm_P2M_GroundTheory_Heights__Heights_DualTopLatticeChange_proof_2b8c651b3054
import Theorems.hex_aa.hex_01.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexDet_proof_45e3ad0c112c
import Theorems.hex_45.hex_89.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexTrans_proof_111d4bda05c6
import Theorems.hex_03.hex_91.Thm_P2M_GroundTheory_Heights__Heights_LinesIdealLatticeFG_proof_67d24ec7f127
import Theorems.hex_78.hex_af.Thm_P2M_GroundTheory_Heights__Heights_LinesIsLattice_proof_02d454bfaf2d
import Theorems.hex_0a.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LinesLatticeBasis_proof_e1dc639893aa
import Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField StackedExceptionalFirstGeometric
noncomputable section
open StackedExceptionalResidueExists
namespace GroundTheory.Heights₂.Heights
namespace DualStackedExcResidueExists
theorem _root_.solution (hσ : DualLatticeModPrime.Statement) :
    DualStackedExcResidueExists.Statement := by
  intro K _ _ i F F' T _ _ b b' a _ hlt hcov _
  obtain ⟨φc, hc, hc'⟩ := exists_mem_not_mem hlt
  set 𝔭 := annIdeal F φc with h𝔭
  have hmax : 𝔭.IsMaximal := annIdeal_isMaximal hlt hcov hc hc'
  let _ : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  obtain ⟨σ, hσs, hσl⟩ := hσ K i F 𝔭 hmax
  set ρ' := rhoDual hlt hcov hc hc' with hρ'
  have hker : ∀ φ : dualLattice F', ρ' φ = 0 ↔ (φ : Fin i → K) ∈ dualLattice F := by
    intro φ
    have hs := coeff_spec hlt hcov hc hc' φ
    change Ideal.Quotient.mk 𝔭 (coeff hlt hcov hc hc' φ) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_annIdeal]
    constructor
    · intro h
      have := add_mem hs h
      rwa [sub_add_cancel] at this
    · intro h
      have := sub_mem h hs
      rwa [sub_sub_cancel] at this
  have hsurj : Function.Surjective ρ' := by
    intro x
    obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨⟨algebraMap (𝓞 K) K l • φc, smul_mem_dual F' l hc⟩, rhoDual_eq hlt hcov hc hc' _ l ?_⟩
    show algebraMap (𝓞 K) K l • φc - algebraMap (𝓞 K) K l • φc ∈ dualLattice F
    rw [sub_self]
    exact zero_mem _
  have hcard : Nat.card (𝓞 K ⧸ 𝔭) = F'.lattice.toAddSubgroup.relIndex F.lattice.toAddSubgroup := by
    rw [← DualLatticeIndex.proof K i F F' hlt.le]
    have hk : (dualLattice F).toAddSubgroup.addSubgroupOf (dualLattice F').toAddSubgroup = ρ'.ker := by
      ext φ
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hker]
      rfl
    rw [AddSubgroup.relIndex, hk, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj]
    exact (Nat.card_congr (Equiv.Set.univ _)).symm
  refine ⟨𝓞 K ⧸ 𝔭, inferInstance, Fintype.ofFinite _, fun t => ρ' (b' t), fun t => σ (b t),
    ⟨Ideal.Quotient.mk 𝔭, ρ', σ, Ideal.Quotient.mk_surjective, hsurj, hσs, hker, ?_, hσl,
      fun t => rfl, fun t => rfl⟩, ?_⟩
  · intro μ φ ψ h
    rw [rhoDual_eq hlt hcov hc hc' ψ (μ * coeff hlt hcov hc hc' φ), map_mul]
    · rfl
    rw [h, map_mul, mul_smul, ← smul_sub]
    exact smul_mem_dual F μ (coeff_spec hlt hcov hc hc' φ)
  · rw [← hcard]
    exact Fintype.card_eq_nat_card
end DualStackedExcResidueExists
end GroundTheory.Heights₂.Heights
