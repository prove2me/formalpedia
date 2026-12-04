-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.step_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:07:30.771496+00:00
-- url     : https://prove2.me/submissions/eec2b9f9-232e-4cb3-9fea-b6d6ebe1678b

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
import Theorems.hex_c1.hex_80.Thm_Formalism_L2_SG_Pf_UnipB_fmat_gA
import Theorems.hex_9e.hex_3d.Thm_Formalism_L2_SG_Pf_UnipB_gA_nfin
import Theorems.hex_44.hex_b2.Thm_Formalism_L2_SG_Pf_UnipB_exists_dL
import Theorems.hex_39.hex_09.Thm_Formalism_L2_SG_Pf_UnipB_exists_cL
import Theorems.hex_3c.hex_a2.Thm_Formalism_L2_SG_Pf_UnipB_kg_of
import Theorems.hex_d3.hex_0d.Thm_Formalism_L2_SG_Pf_UnipB_gE_intDiv
import Theorems.hex_ba.hex_9c.Thm_Formalism_L2_SG_Pf_UnipB_inUJ_of
import Theorems.hex_2f.hex_b9.Thm_Formalism_L2_SG_Pf_UnipB_Mv_mk
import Theorems.hex_19.hex_8f.Thm_Formalism_L2_SG_Pf_UnipB_mem_sset
import Theorems.hex_e8.hex_c3.Thm_Formalism_L2_SG_Pf_UnipB_JBv_graded
import Theorems.hex_02.hex_61.Thm_Formalism_L2_SG_Pf_UnipB_JBv_herm
import Theorems.hex_b0.hex_56.Thm_Formalism_L2_SG_Pf_UnipB_JBv_mul
import Theorems.hex_d5.hex_71.Thm_Formalism_L2_SG_Pf_UnipB_Mv_gA
import Theorems.hex_13.hex_de.Thm_Formalism_L2_SG_Pf_UnipB_Mv_inv
import Theorems.hex_f9.hex_8e.Thm_Formalism_L2_SG_Pf_UnipB_Mv_mul
import Theorems.hex_32.hex_4a.Thm_Formalism_L2_SG_Pf_UnipB_Mv_unitary
import Theorems.hex_8f.hex_46.Thm_Formalism_L2_SG_Pf_UnipB_exists_den
import Theorems.hex_77.hex_d4.Thm_Formalism_L2_SG_Pf_UnipB_gA_GF
import Theorems.hex_ec.hex_b1.Thm_Formalism_L2_SG_Pf_UnipB_gA_ninf
import Theorems.hex_e6.hex_0d.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_neg
import Theorems.hex_09.hex_53.Thm_Formalism_L2_SG_Pf_Unip_cay_unitary
import Theorems.hex_15.hex_dd.Thm_Formalism_L2_SG_Pf_Unip_inPat_map
import Theorems.hex_b5.hex_a9.Thm_Formalism_L2_SG_Pf_Unip_inPat_mono
import Theorems.hex_ee.hex_c9.Thm_Formalism_L2_SG_Pf_Unip_inPat_proj
import Theorems.hex_e4.hex_00.Thm_Formalism_L2_SG_Pf_Unip_inPat_sub
import Theorems.hex_9b.hex_80.Thm_Formalism_L2_SG_Pf_Unip_proj_skew
import Theorems.hex_4b.hex_f3.Thm_Formalism_L2_SG_Pf_Unip_step_mat
import Theorems.hex_c6.hex_b7.Thm_Formalism_L2_SG_Pf_nt_int_mul_of
import Theorems.hex_0a.hex_8a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_inv_mul
import Theorems.hex_31.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_exists_den
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_47.hex_59.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__graded_7d8451dad6d3
import Theorems.hex_77.hex_4b.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__herm_227773abe7ae
import Theorems.hex_f6.hex_6b.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__mul_2d583111494c
import Theorems.hex_f0.hex_7f.Thm_PI_WAU_B_fmat_inv_mul
import Theorems.hex_d8.hex_65.Thm_PI_WAU_exists_den
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
import Theorems.hex_42.hex_e5.Thm_UpperTheory_Reformulated_B_ExistsNatMultipleBasisVectorMemLattice_exists_dL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution (hL : LatStepP X) :
    ∃ ρ : ℝ, ∀ k, 1 ≤ k → ∀ x : X.B.I.Ginf, (∀ v, InPat (lvk X) k (Mv X v x - 1)) →
      ∃ γ ∈ Gam X u, ∃ y : X.B.I.Ginf, (∀ v, InPat (lvk X) (k + 1) (Mv X v y - 1)) ∧
        ∃ s ∈ Sset X ρ, x = γ * y * s := by
  obtain ⟨cL, hcL0, hcL⟩ := exists_cL X
  obtain ⟨dL, hdL0, hdL⟩ := exists_dL X
  obtain ⟨dB, hdB0, hdB⟩ := exists_den (nt_int_mul_of X.B.I) (Bm X)
  obtain ⟨dB', hdB'0, hdB'⟩ := exists_den (nt_int_mul_of X.B.I) (Bm' X)
  have hg0 : 0 < X.B.g := by
    rw [X.g_eq]
    exact Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos
  have ht0 : 0 < X.B.g * cL * dL := Nat.mul_pos (Nat.mul_pos hg0 hcL0) hdL0
  obtain ⟨ρ, -, hρ⟩ := hL (2 ^ N0 D * (dB * dB' * (X.B.g * cL * dL)))
    (Nat.mul_pos (pow_pos two_pos _) (Nat.mul_pos (Nat.mul_pos hdB0 hdB'0) ht0))
  refine ⟨ρ, fun k hk x hx => ?_⟩
  let P : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ :=
    fun v => proj (JBv X v) (JBv' X v) (Mv X v x - 1)
  have hPk : ∀ v, InPat (lvk X) k (P v) := fun v => inPat_proj (JBv_graded X v) (JBv'_graded X v) (hx v)
  have hPs : ∀ v, (P v)ᴴ * JBv X v = -(JBv X v * P v) := fun v =>
    proj_skew (JBv_herm X v) (JBv'_herm X v) (JBv'_mul X v) (JBv_mul X v) _
  obtain ⟨Y, hYk, hYs, hYd, hYb⟩ := hρ k hk P hPk hPs
  have hdiv : ∀ {Y' : Matrix (Kap X) (Kap X) X.B.I.E}, IntDiv (2 ^ N0 D * (dB * dB' * (X.B.g * cL * dL))) Y' →
      IntDiv (X.B.g * cL * dL) (gE X Y' - 1) := fun h => gE_intDiv X hdB0 hdB'0 hdB hdB' h
  have hinv : X.B.I.fmat (gA X hk hYk hYs).2⁻¹ = (gE X (-Y)).map (iE X) := by
    have h1 : X.B.I.fmat (gA X hk hYk hYs).2 * (gE X (-Y)).map (iE X) = 1 := by
      rw [fmat_gA, ← Matrix.map_mul, gE_mul' X hk hYk, Matrix.map_one _ (map_zero _) (map_one _)]
    calc X.B.I.fmat (gA X hk hYk hYs).2⁻¹
        = X.B.I.fmat (gA X hk hYk hYs).2⁻¹ * (X.B.I.fmat (gA X hk hYk hYs).2 * (gE X (-Y)).map (iE X)) := by
          rw [h1, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Cut.fmat_inv_mul, Matrix.one_mul]
  have hγ : (gA X hk hYk hYs).1 ∈ Gam X u :=
    ⟨gA X hk hYk hYs, gA_GF X hk hYk hYs, rfl, gA_ninf X u hk hYk hYs, gA_nfin X u hk hYk hYs,
      kg_of X hcL hdL (fmat_gA X hk hYk hYs) hinv (hdiv hYd) (hdiv (intDiv_neg hYd))⟩
  let Z : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ := fun v => P v - Y.map (X.B.I.φ v)
  have hZk : ∀ v, InPat (lvk X) k (Z v) := fun v => inPat_sub (hPk v) (inPat_map _ hYk)
  have hZs : ∀ v, (Z v)ᴴ * JBv X v = -(JBv X v * Z v) := by
    intro v
    show (P v - Y.map (X.B.I.φ v))ᴴ * JBv X v = -(JBv X v * (P v - Y.map (X.B.I.φ v)))
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hPs v, skew_map X v hYs]
    abel
  have hCu : ∀ v, (cay (N0 D) (Z v))ᴴ * JBv X v * cay (N0 D) (Z v) = JBv X v :=
    fun v => cay_unitary (hZs v) (nil_of_pat X hk (hZk v) _)
  let s : X.B.I.Ginf := fun v => mkUJ (X.B.I.ε v) _ (inUJ_of X v (hCu v))
  have hMs : ∀ v, Mv X v s = cay (N0 D) (Z v) := fun v => Mv_mk X v s _ rfl
  have hsS : s ∈ Sset X ρ := mem_sset X fun v => ⟨Z v, fun i j => hYb v i j, rfl⟩
  refine ⟨(gA X hk hYk hYs).1, hγ, (gA X hk hYk hYs).1⁻¹ * x * s⁻¹, fun v => ?_, s, hsS, by group⟩
  rw [Mv_mul, Mv_mul, Mv_inv, Mv_inv, Mv_gA, hMs]
  have h := step_mat (JBv_graded X v) (JBv'_graded X v) (JBv_herm X v) (JBv'_herm X v) (JBv'_mul X v)
    (JBv_mul X v) (2 * D.R.rS + 1) (Mv_unitary X v x) (hx v) (inPat_map (X.B.I.φ v) hYk) (skew_map X v hYs)
  exact inPat_mono (by omega) h
end Formalism.L2.SG.Pf.UnipB
