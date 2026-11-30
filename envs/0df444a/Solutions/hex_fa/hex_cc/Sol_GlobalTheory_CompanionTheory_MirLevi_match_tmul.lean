-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.match_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:11:28.014569+00:00
-- url     : https://prove2.me/submissions/d54560e5-e1f6-4d4a-b0ad-777620c221a5

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Theorems.hex_3b.hex_24.Thm_GlobalTheory_CompanionTheory_MirLevi_pg_gp
import Theorems.hex_25.hex_0b.Thm_GlobalTheory_CompanionTheory_MirLevi_det_pg
import Theorems.hex_de.hex_cf.Thm_GlobalTheory_CompanionTheory_MirLevi_rho0_tmul
import Theorems.hex_00.hex_e7.Thm_GlobalTheory_CompanionTheory_MirLevi_rhoR_tmul
import Theorems.hex_c4.hex_e7.Thm_GlobalTheory_CompanionTheory_MirLevi_scal_one
import Theorems.hex_1f.hex_7c.Thm_GlobalTheory_CompanionTheory_MirLevi_sm3
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
open GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.SmGL
open scoped TensorProduct
variable {t : ℕ} (τ : MRep k 0) (σ : GRep k (t + 1))
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (m : Mir k (0 + t)) (a : τ.V) (b : σ.V) :
    TensorProduct.congr (eMk τ) (LinearEquiv.refl ℂ σ.V)
      (twist (twist ((rho0 τ σ).comp (iotaH t)) (dpowM (0 + t) 1)) (dpowM (0 + t) (-1 / 2)) m (a ⊗ₜ[ℂ] b)) =
    ((rhoR τ σ).comp (iotaG t)) m (TensorProduct.congr (eMk τ) (LinearEquiv.refl ℂ σ.V) (a ⊗ₜ[ℂ] b)) := by
  have hq : (pgProj k 0 (t + 1) (iotaH t m)).2 = ((gpProj k 0 t (iotaG t m)).2 : GL (Fin (t + 1)) k) :=
    pg_gp t m (hlv t m) (iotaG t m).2
  have hd : Matrix.GeneralLinearGroup.det (pgProj k 0 (t + 1) (iotaH t m)).2 =
      Matrix.GeneralLinearGroup.det (m : GL (Fin (0 + t + 1)) k) := by
    rw [hq]
    exact det_pg t m (iotaG t m).2
  have hs := scal_one (Matrix.GeneralLinearGroup.det (m : GL (Fin (0 + t + 1)) k))
  rw [twist_apply, twist_apply]
  show TensorProduct.congr (eMk τ) (LinearEquiv.refl ℂ σ.V) (_ • _ • rho0 τ σ (iotaH t m) (a ⊗ₜ[ℂ] b)) =
    rhoR τ σ (iotaG t m) (eMk τ a ⊗ₜ[ℂ] b)
  have h3 : ((dpow (k := k) (t + 1) (-((0 + 1 : ℕ) : ℝ) / 2) (pgProj k 0 (t + 1) (iotaH t m)).2 : ℂˣ) : ℂ) =
      ((absPow k (((-((0 + 1 : ℕ) : ℝ) / 2 : ℝ)) : ℂ) (Matrix.GeneralLinearGroup.det (m : GL (Fin (0 + t + 1)) k)) : ℂˣ) : ℂ) :=
    congrArg (fun d : kˣ => ((absPow k (((-((0 + 1 : ℕ) : ℝ) / 2 : ℝ)) : ℂ) d : ℂˣ) : ℂ)) hd
  rw [rho0_tmul, rhoR_tmul, h3, hq, map_smul, map_smul, map_smul, TensorProduct.congr_tmul]
  exact sm3 _ _ _ hs _
end GlobalTheory.CompanionTheory.MirLevi
