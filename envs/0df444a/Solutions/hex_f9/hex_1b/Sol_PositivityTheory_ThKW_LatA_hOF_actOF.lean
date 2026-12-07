-- Prove2me | solution 1 for PositivityTheory.ThKW.LatA.hOF_actOF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:52.885981+00:00
-- url     : https://prove2.me/submissions/db3e843a-fa0b-4d80-ad18-1d834b4d5b3d

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_b1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSelfOfTrivial
import Definitions.hex_1b.hex_ba.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SumFourEqTrace
import Theorems.hex_de.hex_62.Thm_PositivityTheory_ThKW_LatA_sum_unitary
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_54.hex_14.Thm_GlobalTheory_SymplOInv_sum_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
open GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LatA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKW.LatA
theorem _root_.solution (hS : IsHermND σ JS) (g : GAF σ JS) (h : GAF σ JT) (x y : WOF F E nS nT) :
    hOF σ JS JT (actOF σ JS JT g h x) (actOF σ JS JT g h y) = hOF σ JS JT x y := by
  have h1 : JS⁻¹.map (incAF F E) * JS.map (incAF F E) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.2)]
    exact Matrix.map_one _ (incAF F E).map_zero (incAF F E).map_one
  exact sum_unitary (cAF σ) (JT.map (incAF F E)) (mtF σ JT h) (JS⁻¹.map (incAF F E)) (JS.map (incAF F E)) (mtF σ JS g⁻¹)
    h1 h.2 (g⁻¹).2 x y
end PositivityTheory.ThKW.LatA
