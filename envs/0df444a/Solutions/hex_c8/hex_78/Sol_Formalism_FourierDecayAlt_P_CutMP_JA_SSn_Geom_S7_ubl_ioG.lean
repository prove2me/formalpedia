-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.ubl_ioG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:27:12.245173+00:00
-- url     : https://prove2.me/submissions/12416317-6aba-4380-a0ae-1824543a569f

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_8c.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_adj_pd
import Theorems.hex_a7.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_geG_sub
import Theorems.hex_f7.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_entry
import Theorems.hex_05.hex_90.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_neg
import Theorems.hex_86.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_sub
import Theorems.hex_e8.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_dlast_det
import Theorems.hex_2b.hex_dd.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_const
import Theorems.hex_99.hex_13.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_invpow
import Theorems.hex_5f.hex_da.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_mono
import Theorems.hex_b4.hex_ea.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_mul
import Theorems.hex_82.hex_28.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_poly
import Theorems.hex_3f.hex_cf.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_sub
import Theorems.hex_e9.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_ubl_add
import Theorems.hex_c2.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_ubl_mmul
import Theorems.hex_b5.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_ubl_pi
import Theorems.hex_32.hex_cf.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_ubl_star
import Theorems.hex_d4.hex_cb.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_ubl_sum
import Theorems.hex_88.hex_2e.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_det
import Theorems.hex_9c.hex_ca.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_entry
import Theorems.hex_d1.hex_38.Thm_Formalism_FourierDecayAlt_P_gram_function_last_minor
import Theorems.hex_06.hex_35.Thm_Formalism_FourierDecayAlt_P_zhat_pd
import Theorems.hex_80.hex_37.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
theorem _root_.solution {ε : ℝ} {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    (hnu' : ∀ n, UBL (nuG' z z') (geG k r z z' ε) n (r + 1) (2 * (r + 1))) (hε : 0 < ε) (n : ℕ) :
    UBL (ioG z z') (geG k r z z' ε) n (4 * (r + 1)) (2 * (r + 1)) := by
  set S := geG k r z z' ε
  have hSG : S ⊆ GV k r := geG_sub z z' ε
  have hc : ∀ (M0 : Mat k r) (i j : Fin (2 * r + k + 1)) (e : ℕ), UBL (fun _ : Mat k r => M0 i j) S n e (2 * (r + 1)) :=
    fun M0 i j e => ubl_mono hSG (ubl_const (M0 i j) hSG n _) (Nat.zero_le e) le_rfl
  have hg : ∀ i j : Fin (2 * r + k + 1), UBL (fun g : Mat k r => g i j) S n 1 (2 * (r + 1)) :=
    fun i j => ubl_poly (pd_entry i j) S hSG n _
  have hdetP : U.IsPolyDeg (r + 1) (fun g : Mat k r => (Zhat k r z z' g).det) :=
    pd_det (fun g : Mat k r => Zhat k r z z' g) fun a b => zhat_pd k r z z' a b
  have hdet : UBL (fun g => -((Zhat k r z z' g).det)⁻¹) S n 0 (2 * (r + 1)) := by
    have h := ubl_invpow hdetP hSG hε (fun g hg => by
      rw [← dlast_det]; exact Formalism.FourierDecayAlt.P.gram_function_last_minor k r z z' hz.2.le hz'.2.le g ε hg.2) 1 n
    exact ubl_neg hSG (ubl_mono hSG (by simpa using h) le_rfl (by omega))
  have hadj : ∀ a b, UBL (fun g => (Zhat k r z z' g).adjugate a b) S n r (2 * (r + 1)) :=
    fun a b => ubl_poly (adj_pd z z' a b) S hSG n _

  have hLm : ∀ i j, UBL (fun g => PI.UnitaryGroupMassFormula.GsFr.Lm k r z z' g i j) S n (r + 1) (2 * (r + 1)) := by
    intro i j
    have e : (fun g => PI.UnitaryGroupMassFormula.GsFr.Lm k r z z' g i j) = fun g => (fun _ => (1 : Mat k r) i j) g +
        ∑ c : Fin (r + 1), ∑ a : Fin (r + 1), (-((Zhat k r z z' g).det)⁻¹ * (Zhat k r z z' g).adjugate c a) *
          ((fun _ => PI.UnitaryGroupMassFormula.GsFr.Rk k r (fvec k r z' c) (fvec k r z a)) g * g) i j := by
      funext g
      simp [PI.UnitaryGroupMassFormula.GsFr.Lm, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
    rw [e]
    refine ubl_add hSG (hc 1 i j _) (ubl_sum hSG _ fun c _ => ubl_sum hSG _ fun a _ => ?_)
    have h1 := ubl_mul hSG (ubl_mul hSG hdet (hadj c a))
      (ubl_mmul hSG (fun i j => hc (PI.UnitaryGroupMassFormula.GsFr.Rk k r (fvec k r z' c) (fvec k r z a)) i j 0) hg i j)
    exact ubl_mono hSG (by simpa using h1) (by omega) le_rfl
  have hPhi : ∀ i j, UBL (fun g => PI.UnitaryGroupMassFormula.GsFr.Phi k r z z' g i j) S n (r + 2) (2 * (r + 1)) := by
    intro i j
    have h1 := ubl_mmul hSG (ubl_mmul hSG (fun i j => hc (PI.UnitaryGroupMassFormula.GsFr.Pm k r z) i j 0) hg) hLm i j
    exact ubl_mono hSG (by simpa [PI.UnitaryGroupMassFormula.GsFr.Phi] using h1) (by omega) le_rfl
  have hv : ∀ i, UBL (fun g => nuG' z z' g i) S n (r + 1) (2 * (r + 1)) := fun i => ubl_entry hSG (hnu' n) i
  have hRk : ∀ i j, UBL (fun g => PI.UnitaryGroupMassFormula.GsFr.Rk k r (nuG' z z' g) (nuG' z z' g) i j) S n (2 * (r + 1))
      (2 * (r + 1)) := by
    intro i j
    have e : (fun g => PI.UnitaryGroupMassFormula.GsFr.Rk k r (nuG' z z' g) (nuG' z z' g) i j) = fun g =>
        nuG' z z' g i * ∑ l, star (nuG' z z' g l) * (fun _ => Hpk k r l j) g := by
      funext g
      simp [PI.UnitaryGroupMassFormula.GsFr.Rk, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct]
    rw [e]
    have h1 := ubl_mul hSG (hv i) (ubl_sum hSG Finset.univ fun l _ =>
      ubl_mul hSG (ubl_star hSG (hv l)) (hc (Hpk k r) l j 0))
    exact ubl_mono hSG (by simpa using h1) (by omega) le_rfl
  have hPp : ∀ i j, UBL (fun g => PpG z z' g i j) S n (2 * (r + 1)) (2 * (r + 1)) := by
    intro i j
    have h1 := ubl_mmul hSG hRk (fun i j => hc (PI.UnitaryGroupMassFormula.GsFr.Pm k r z') i j 0) i j
    have h2 := ubl_sub hSG (hc (PI.UnitaryGroupMassFormula.GsFr.Pm k r z') i j (2 * (r + 1))) (by simpa using h1)
    simpa [PpG, Matrix.sub_apply] using h2
  have hio : ∀ i j, UBL (fun g => ioG z z' g i j) S n (4 * (r + 1)) (2 * (r + 1)) := by
    intro i j
    have h1 := ubl_mmul hSG hPhi hPp i j
    exact ubl_mono hSG (by simpa [ioG] using h1) (by omega) le_rfl
  exact ubl_pi hSG fun i => ubl_pi hSG fun j => hio i j
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
