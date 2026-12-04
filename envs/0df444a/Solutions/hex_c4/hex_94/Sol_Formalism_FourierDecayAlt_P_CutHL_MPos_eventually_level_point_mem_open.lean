-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.MPos.eventually_level_point_mem_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:19:54.736719+00:00
-- url     : https://prove2.me/submissions/2b4922a2-5f9f-4933-a5e6-cf56d320e21b

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusPosOfParts
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_c2.hex_61.Thm_Formalism_FourierDecayAlt_P_G3_aux
import Theorems.hex_0c.hex_a9.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_det
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b1.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBG_contDiff_starC
import Theorems.hex_da.hex_93.Thm_Formalism_FourierDecayAlt_P_PBH_castM_cont
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_3a.hex_b1.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerA
import Theorems.hex_22.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerB
import Theorems.hex_65.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_ell
import Theorems.hex_7d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromCols
import Theorems.hex_e6.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromRows
import Theorems.hex_d1.hex_25.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_lowW
import Theorems.hex_6a.hex_5f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_strictUpper
import Theorems.hex_02.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_subS
import Theorems.hex_23.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_supS
import Theorems.hex_67.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_upper
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_psi_comp
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local fun_prop] Formalism.FourierDecayAlt.P.PBG.contDiff_starC
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerA
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerB
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_ell
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromCols
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromRows
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_lowW
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_strictUpper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_subS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_supS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_upper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.continuous_psi_comp


section
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL.MPos
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.Qx5
section aux
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
private theorem eventually_level_point_mem_open_lemma {k r j : ℕ} (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0)
    {τ : ℂ} (hτ : τ ≠ 0) (γ : B.Mat k (r - (j + 1))) :
    ContinuousAt (fun τ' => x0 k r j hj Z τ' γ) τ := by
  have hr : (j + 1) + (r - (j + 1)) = r := by omega
  have hz : Continuous fun τ' : ℂ => zfull Z τ' := by
    unfold zfull U.blk2
    fun_prop
  have hL : Continuous fun p : Matrix (Fin (j+1)) (Fin (j+1)) ℂ × Matrix (Fin (j+1)) (Fin (j+1)) ℂ =>
      D.castM hr (U.blk3 (k := k) 0 0 (p.1 * G.wMat (j+1)) 0 γ 0 (G.wMat (j+1) * p.2) 0 0) := by
    unfold U.blk3
    have := PBH.castM_cont (k := k) hr
    fun_prop
  have hdet : (zfull Z τ)ᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose, zfull_det]
    exact star_ne_zero.mpr (mul_ne_zero hZ hτ)
  have h1 : ContinuousAt (Inv.inv : Matrix (Fin (j+1)) (Fin (j+1)) ℂ → _) (zfull Z τ)ᴴ := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have h2 : ContinuousAt (fun N : Matrix (Fin (j+1)) (Fin (j+1)) ℂ => Nᴴ⁻¹) (zfull Z τ) :=
    ContinuousAt.comp (g := Inv.inv) (f := fun N : Matrix (Fin (j+1)) (Fin (j+1)) ℂ => Nᴴ) h1
      continuous_id.matrix_conjTranspose.continuousAt
  have hK : ContinuousAt (fun N : Matrix (Fin (j+1)) (Fin (j+1)) ℂ =>
      D.castM hr (U.mMap k (j + 1) (r - (j + 1)) N γ)) (zfull Z τ) :=
    hL.continuousAt.comp (f := fun N : Matrix (Fin (j+1)) (Fin (j+1)) ℂ => (Nᴴ⁻¹, N))
      (h2.prodMk continuousAt_id)
  exact hK.comp (f := fun τ' => zfull Z τ') hz.continuousAt
end aux
end Formalism.FourierDecayAlt.P.CutHL.MPos
end
end

set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL Formalism.FourierDecayAlt.P.CutHL.MPos
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.Qx5
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutHL.MPos
theorem _root_.solution {k r j : ℕ} (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0) {τ : ℂ}
    (hτ : τ ≠ 0) (γ : B.Mat k (r - (j + 1))) {Dm : Set (Q.Mx k r)} (hD : IsOpen Dm)
    (hx : x0 k r j hj Z τ γ ∈ Dm) : ∀ᶠ τ' in 𝓝 τ, τ' ≠ 0 ∧ x0 k r j hj Z τ' γ ∈ Dm := by
  have hc := eventually_level_point_mem_open_lemma hj hZ hτ γ
  exact (eventually_ne_nhds hτ).and (hc.preimage_mem_nhds (hD.mem_nhds hx))
end Formalism.FourierDecayAlt.P.CutHL.MPos
