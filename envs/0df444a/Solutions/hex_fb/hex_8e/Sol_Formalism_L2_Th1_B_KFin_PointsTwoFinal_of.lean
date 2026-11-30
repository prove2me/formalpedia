-- Prove2me | solution 1 for Formalism.L2.Th1.B.KFin.PointsTwoFinal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:59:25.743189+00:00
-- url     : https://prove2.me/submissions/959493a3-20a6-4852-a37a-601df485ba98

import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_42.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_Th0FromPhPrime
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LatticePointInKernelSubgroup
import Theorems.hex_f7.hex_70.Thm_Formalism_L2_Th1_B_KFin_norm_coe
import Theorems.hex_66.hex_69.Thm_Formalism_L2_Th1_B_KFin_norm_two
import Theorems.hex_aa.hex_18.Thm_Formalism_L2_Th1_B_KFin_lattice_point_in_kernel_subgroup
import Theorems.hex_6a.hex_7a.Thm_Formalism_L2_Th1_B_KFin_ptW_neg
import Theorems.hex_7d.hex_f6.Thm_Formalism_L2_Th1_B_KFin_kernel_subgroup_add_mem
import Theorems.hex_07.hex_0b.Thm_Formalism_L2_Th1_B_KFin_kernel_subgroup_neg_mem
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_ed.hex_6e.Thm_Formalism_L2_Th1_D_FAux_norm_coe
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_30.hex_50.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_neg
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_75.hex_a3.Thm_Formalism_L2_Th1_E_ptWAdd
import Theorems.hex_3b.hex_5a.Thm_Formalism_L2_Th1_E_ptWZero
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_ef.hex_13.Thm_Formalism_L2_Th1_F_mulStableIntegral
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KFin
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW inW px py IntCurve OneUnit GaussOne)
open Classical
namespace Formalism.L2.Th1.B.KFin
theorem _root_.solution (hK : KernelIntegral) (hS : KernelStableUnderMultiplier) (hU2 : TwoTorsionKernelUnique) :
    PointsTwoFinal := by
  intro L ι W hU hW ha1 α ω₀ b b' hα hmul hb hb' hnb hnb' hω hc
  have hK' := hK L ι W hU hW ha1 α b hα hmul hb hnb
  have hS' := hS L ι W hU hW ha1 α b hα hmul hb hnb
  have hadd := Formalism.L2.Th1.E.ptWAdd 2 L ι W hU
  have hzero := Formalism.L2.Th1.E.ptWZero 2 L ι W hU
  obtain ⟨tr, n, htr, hn, -⟩ := Formalism.L2.Th1.F.mulStableIntegral L α hmul
  have hcm : MulStable L (conj α) := by
    intro ω hω'
    have e : conj α * ω = tr • ω - α * ω := by
      rw [zsmul_eq_mul, ← htr]; ring
    rw [e]
    exact sub_mem (zsmul_mem hω' _) (hmul ω hω')
  have h2n : (2 : ℤ) ∣ n := by
    have h1 : ι α * ι (conj α) = (n : ℂ_[2]) := by rw [← map_mul, hn, map_intCast]
    rw [hb, hb'] at h1
    have h2 : ‖(n : ℂ_[2])‖ < 1 := by
      rw [← h1, norm_mul, norm_coe, norm_coe]
      have e1 : ‖(b : ℚ_[2])‖ = 1 := hnb
      have e2 : ‖(b' : ℚ_[2])‖ < 1 := hnb'
      rw [e1, one_mul]
      exact e2
    have h3 : ‖((n : ℤ_[2]))‖ < 1 := by
      have e : (n : ℂ_[2]) = ((((n : ℤ_[2]) : ℚ_[2])) : ℂ_[2]) := by
        have : (((n : ℤ_[2]) : ℚ_[2])) = (n : ℚ_[2]) := by push_cast; rfl
        rw [this]
        exact (map_intCast (algebraMap ℚ_[2] ℂ_[2]) n).symm
      rw [e, norm_coe] at h2
      exact h2
    exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd n).1 h3
  obtain ⟨m, rfl⟩ := h2n
  have key : ∀ z, 2 * z ∈ L.lattice → conj α * (α * z) ∈ L.lattice := by
    intro z hz
    have e : conj α * (α * z) = m • (2 * z) := by
      rw [zsmul_eq_mul]
      have : conj α * (α * z) = (α * conj α) * z := by ring
      rw [this, hn]
      push_cast
      ring
    rw [e]
    exact zsmul_mem hz _
  have ht0 : ω₀ / 2 ∉ L.lattice := fun h => hc (hcm _ h)
  have h2t0 : 2 * (ω₀ / 2) ∈ L.lattice := by
    have : 2 * (ω₀ / 2) = ω₀ := by ring
    rw [this]; exact hω
  have first : ¬ InFormalGroupPoints (ptW 2 L ι W (ω₀ / 2)) := by
    intro H
    have h1 := hS' _ H
    have h2 : α * (ω₀ / 2) ∉ L.lattice := fun h => hK' _ h ht0 H
    have d1 : ptW 2 L ι W (α * (ω₀ / 2)) + ptW 2 L ι W (α * (ω₀ / 2)) = 0 := by
      rw [← hadd, hzero]
      have : α * (ω₀ / 2) + α * (ω₀ / 2) = α * ω₀ := by ring
      rw [this]; exact hmul _ hω
    have d2 : ptW 2 L ι W (ω₀ / 2) + ptW 2 L ι W (ω₀ / 2) = 0 := by
      rw [← hadd, hzero]
      have : ω₀ / 2 + ω₀ / 2 = ω₀ := by ring
      rw [this]; exact hω
    have heq := (hU2 ℂ_[2] W hW norm_two ha1 (ptW 2 L ι W (α * (ω₀ / 2))) (ptW 2 L ι W (ω₀ / 2))
      (fun h => h2 ((hzero _).1 h)) d1 h1).2 (fun h => ht0 ((hzero _).1 h)) d2 H
    have hd : α * (ω₀ / 2) - ω₀ / 2 ∈ L.lattice := by
      rw [← hzero, sub_eq_add_neg, hadd, ptW_neg hU, heq, add_neg_cancel]
    apply hc
    have e : conj α * (ω₀ / 2) = conj α * (α * (ω₀ / 2)) - conj α * (α * (ω₀ / 2) - ω₀ / 2) := by
      ring
    rw [e]
    exact sub_mem (key _ h2t0) (hcm _ hd)
  refine ⟨first, ?_, ?_⟩
  · intro Q hQ H
    apply first
    have e : ω₀ / 2 = α * Q + -(α * Q - ω₀ / 2) := by ring
    rw [e]
    exact kernel_subgroup_add_mem hU hW _ _ (hS' _ H) (kernel_subgroup_neg_mem hU hW _ (lattice_point_in_kernel_subgroup hU _ hQ))
  · intro z hz h2z
    apply hc
    have e : conj α * (ω₀ / 2) = conj α * (α * z) - conj α * (α * z - ω₀ / 2) := by ring
    rw [e]
    exact sub_mem (key _ h2z) (hcm _ hz)
end Formalism.L2.Th1.B.KFin
