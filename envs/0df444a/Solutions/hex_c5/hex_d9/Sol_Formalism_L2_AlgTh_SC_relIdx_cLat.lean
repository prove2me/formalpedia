-- Prove2me | solution 1 for Formalism.L2.AlgTh.SC.relIdx_cLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:12.782723+00:00
-- url     : https://prove2.me/submissions/ada4128a-92a6-46cd-b0e0-ee2298ec4902

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
import Theorems.hex_0e.hex_df.Thm_Formalism_L2_AlgTh_SC_mem_cLat
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_0e.hex_45.Thm_Formalism_L2_Th1_H_exists_basis_of_lattice
import Theorems.hex_6f.hex_87.Thm_Formalism_L2_Th1_H_relIndex_map_real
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
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H
open Formalism.L2.AlgTh.SC
variable {n : Type} [Fintype n]
namespace Formalism.L2.AlgTh.SC
theorem _root_.solution (Λ : AddSubgroup (n → ℂ)) (hL : IsLat Λ) (c : ℂ) (hc : c ≠ 0)
    (hcΛ : ∀ x ∈ Λ, c • x ∈ Λ) :
    (relIdx (cLat c Λ) Λ : ℝ) = Complex.normSq c ^ Fintype.card n := by
  obtain ⟨b, hb⟩ := exists_basis_of_lattice Λ hL.1 hL.2
  let f : (n → ℂ) ≃ₗ[ℝ] (n → ℂ) := (LinearEquiv.smulOfNeZero ℂ (n → ℂ) c hc).restrictScalars ℝ
  have hmap : cLat c Λ = Λ.map (f : (n → ℂ) →ₗ[ℝ] (n → ℂ)).toAddMonoidHom := by
    ext y
    rw [mem_cLat, AddSubgroup.mem_map]
    rfl
  have hle : Λ.map (f : (n → ℂ) →ₗ[ℝ] (n → ℂ)).toAddMonoidHom ≤ Λ := by
    rw [← hmap]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_cLat.1 hy
    exact hcΛ x hx
  have key := relIndex_map_real Λ Λ le_rfl b b hb hb f hle
  have hdet : LinearMap.det (f : (n → ℂ) →ₗ[ℝ] (n → ℂ)) = Complex.normSq c ^ Fintype.card n := by
    have e : (f : (n → ℂ) →ₗ[ℝ] (n → ℂ))
        = ((c • LinearMap.id : (n → ℂ) →ₗ[ℂ] (n → ℂ))).restrictScalars ℝ := by
      ext x
      rfl
    rw [e, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one,
      Module.finrank_fintype_fun_eq_card, map_pow, Algebra.norm_complex_apply]
  unfold relIdx
  rw [hmap, key, AddSubgroup.relIndex_self, Nat.cast_one, one_mul, hdet,
    abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg c) _)]
end Formalism.L2.AlgTh.SC
