-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelConj.par_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:27:31.652314+00:00
-- url     : https://prove2.me/submissions/844ef102-2416-4f62-9bba-e6cc6061000b

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_4a.hex_2a.Thm_PositivityTheory_ThKEst_Sieg_realAd_inf
import Theorems.hex_07.hex_16.Thm_PositivityTheory_ThKEst_Sieg_realAd_snd
import Theorems.hex_63.hex_e1.Thm_PositivityTheory_ThKR_unitary_matHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelConj
open GlobalTheory.Orb (archMat archMat_apply archMat_eq_archEquiv)
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' realAd_inf realAd_snd)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (realAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.SiegelConj
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {p : GAd σ J}
    (hp : p ∈ minPar σ J X) : ∃ B L : Matrix (Fin r) (Fin r) (AF F ⊗[F] E),
      (matHom _ σ J p).1 * adMat F X = adMat F X * B ∧ B.BlockTriangular id ∧
      cT (sigR (AF F) σ) (adMat F X) * JR (F := F) (AF F) J * (matHom _ σ J p).1 =
        L * (cT (sigR (AF F) σ) (adMat F X) * JR (F := F) (AF F) J) ∧ ∀ i j : Fin r, i < j → L i j = 0 := by
  obtain ⟨B, hB, e⟩ := hp
  obtain ⟨B', hB', e'⟩ := inv_mem_minPar h hJ hW ⟨B, hB, e⟩
  refine ⟨B, cT (sigR (AF F) σ) B', e, hB, ?_, fun i j hij => ?_⟩
  · have h1 : (matHom _ σ J p⁻¹).1 * (matHom _ σ J p).1 = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have h2 : cT (sigR (AF F) σ) (matHom _ σ J p⁻¹).1 * JR (F := F) (AF F) J = JR (F := F) (AF F) J * (matHom _ σ J p).1 := by
      conv_rhs => rw [← unitary_matHom p⁻¹]
      rw [Matrix.mul_assoc _ (matHom _ σ J p⁻¹).1, h1, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← Formalism.UG.cT_mul, e', Formalism.UG.cT_mul, Matrix.mul_assoc]
  · change sigR (AF F) σ (B' j i) = 0
    rw [hB' (show id i < id j from hij), map_zero]
end GlobalTheory.CompanionTheory.SiegelConj
