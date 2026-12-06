-- Prove2me | solution 1 for GlobalTheory.T.strictFundamentalSet_unipotent_on_besselModels
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:16:03.80691+00:00
-- url     : https://prove2.me/submissions/ed40b4ef-882b-428b-9a85-03f2d6c2c9fb

import Mathlib
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModelsStatement
import Theorems.hex_9a.hex_74.Thm_Formalism_L2_SG_Pf_NOsub_coe
import Theorems.hex_1e.hex_9c.Thm_GlobalTheory_TypeAsm_CovTrans_back_trI
import Theorems.hex_24.hex_d4.Thm_GlobalTheory_TypeAsm_CovTrans_measurable_back
import Theorems.hex_df.hex_b3.Thm_GlobalTheory_TypeAsm_CovTrans_measurable_trI
import Theorems.hex_17.hex_31.Thm_GlobalTheory_TypeAsm_CovTrans_range_trI
import Theorems.hex_f0.hex_66.Thm_GlobalTheory_TypeAsm_CovTrans_trI_back
import Theorems.hex_27.hex_f5.Thm_GlobalTheory_TypeAsm_CovTrans_trI_inj
import Theorems.hex_00.hex_de.Thm_GlobalTheory_TypeAsm_CovTrans_trI_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
section Gen
variable {n m : ℕ} {ε : Fin n → Bool}
theorem inUJ_conj (Q : Matrix (Fin n) (Fin m) ℂ) (Qi : Matrix (Fin m) (Fin n) ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
    (hQ : Q * Qi = 1) (hH : Qᴴ * Formalism.REAL.Jm ε * Q = H) (x : Matrix (Fin m) (Fin m) ℂ) (hx : xᴴ * H * x = H) :
    Formalism.REAL.inUJ ε (Q * x * Qi) := by
  unfold Formalism.REAL.inUJ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc Qiᴴ * (xᴴ * Qᴴ) * Formalism.REAL.Jm ε * (Q * x * Qi) = Qiᴴ * (xᴴ * (Qᴴ * Formalism.REAL.Jm ε * Q) * x) * Qi := by
        simp only [Matrix.mul_assoc]
    _ = Qiᴴ * (Qᴴ * Formalism.REAL.Jm ε * Q) * Qi := by rw [hH, hx, ← hH]
    _ = (Q * Qi)ᴴ * Formalism.REAL.Jm ε * (Q * Qi) := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Formalism.REAL.Jm ε := by rw [hQ]; simp
end Gen
end GlobalTheory.TypeAsm.CovTrans
end
end
section
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
section Back
variable {D : D7} {X : HidaSetting D} (C : Choice X 1)
theorem measurableSet_Sg : MeasurableSet (Sg C) := by
  have : Sg C = ⋂ τ, (fun x : D.what₂.Tau → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS => x τ) ⁻¹'
      {y : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS | Formalism.REAL.inUJ (X.B.I.ε (vOf X τ)) (C.Q τ * Matrix.of y * C.Qi τ)} := by
    ext x; simp [Sg]
  rw [this]
  refine MeasurableSet.iInter (fun τ => measurable_pi_apply τ ?_)
  apply IsClosed.measurableSet
  unfold Formalism.REAL.inUJ
  have hm : Continuous (fun y : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS => C.Q τ * Matrix.of y * C.Qi τ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact isClosed_eq ((hm.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hm) continuous_const
end Back
end GlobalTheory.TypeAsm.CovTrans
end
end
section
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
section Back
variable {D : D7} {X : HidaSetting D} (C : Choice X 1)
theorem measEmb_trI : MeasurableEmbedding (trI C) :=
  MeasurableEmbedding.of_measurable_inverse (measurable_trI C) (by rw [range_trI]; exact measurableSet_Sg C)
    (measurable_back C) (back_trI C)
end Back
end GlobalTheory.TypeAsm.CovTrans
end
end
section
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
theorem isFund_trI : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word) (C : Choice X 1),
    GlobalTheory.DegVol.IsFund (trI C '' Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u)
      (GlobalTheory.DegVol.RP D.R.k D.R.rS (fun _ => 1)) (trI C '' Y.FN u) := by
  intro D X Y u C
  have hsub : ∀ a b, a ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u → b ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u →
      a * b⁻¹ ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u := by
    intro a b ha hb
    rw [← Formalism.L2.SG.Pf.NOsub_coe X u Y.hK] at ha hb ⊢
    exact Subgroup.mul_mem _ ha (Subgroup.inv_mem _ hb)
  obtain ⟨hFm, hcov, hstr⟩ := Y.FN_fund u
  refine ⟨(measEmb_trI C).measurableSet_image.2 hFm, fun x hx => ?_⟩
  have hxS : x ∈ Sg C := fun τ =>
    inUJ_conj _ _ _ (C.isT τ).2.1 (C.isT τ).2.2.1 _ (hx τ).1.1
  have hy : trI C (back C x) = x := trI_back C hxS
  obtain ⟨s, hs, hsF⟩ := hcov (back C x)
  refine ⟨trI C s, ⟨⟨s, hs, rfl⟩, ?_⟩, ?_⟩
  · rw [← hy, ← trI_mul]
    exact ⟨_, hsF, rfl⟩
  · rintro m ⟨⟨s', hs', rfl⟩, ⟨f, hf, hfe⟩⟩
    rw [← hy, ← trI_mul] at hfe
    have e : f = s' * back C x := trI_inj C hfe
    rw [e] at hf
    have h1 := hstr _ hsF (s' * s⁻¹) (hsub _ _ hs' hs) (by rwa [mul_assoc, inv_mul_cancel_left])
    rw [mul_inv_eq_one.1 h1]
end GlobalTheory.TypeAsm.CovTrans
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word) (C : Choice X 1),
    GlobalTheory.DegVol.IsFund (trI C '' Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u)
      (GlobalTheory.DegVol.RP D.R.k D.R.rS (fun _ => 1)) (trI C '' Y.FN u) := by
  first | exact @GlobalTheory.TypeAsm.CovTrans.isFund_trI | exact GlobalTheory.TypeAsm.CovTrans.isFund_trI | (intros; apply GlobalTheory.TypeAsm.CovTrans.isFund_trI <;> assumption)
