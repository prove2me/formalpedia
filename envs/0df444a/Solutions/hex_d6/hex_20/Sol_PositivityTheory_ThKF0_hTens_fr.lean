-- Prove2me | solution 1 for PositivityTheory.ThKF0.hTens_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:42:59.494279+00:00
-- url     : https://prove2.me/submissions/5c607986-40be-453a-b961-8caf27431753

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7e.hex_2e.Thm_PositivityTheory_Mix_Adapt_hTens_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
namespace PositivityTheory.ThKF0
theorem _root_.solution {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [DecidableEq α] [DecidableEq β]
    (J : Matrix α α (AE F E)) (J' : Matrix β β (AE F E)) {P : Matrix α α' (AE F E)} {Q : Matrix α' α (AE F E)} (h : P * Q = 1)
    {P' : Matrix β β' (AE F E)} {Q' : Matrix β' β (AE F E)} (h' : P' * Q' = 1) (z z' : Matrix α β (AE F E)) :
    hTens (cA σ) J J' z z' = hTens (cA σ) (Pᵀ * J * P.map (cA σ)) (P'ᵀ * J' * P'.map (cA σ)) (Q * z * Q'ᵀ) (Q * z' * Q'ᵀ) := by
  have e : ∀ z : Matrix α β (AE F E), P * (Q * z * Q'ᵀ) * P'ᵀ = z := fun z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, h',
      Matrix.transpose_one, Matrix.mul_one]
  rw [← hTens_mul, e, e]
end PositivityTheory.ThKF0
