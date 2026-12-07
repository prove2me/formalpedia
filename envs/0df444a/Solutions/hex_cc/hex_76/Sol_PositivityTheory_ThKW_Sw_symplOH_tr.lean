-- Prove2me | solution 1 for PositivityTheory.ThKW.Sw.symplOH_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:38.217156+00:00
-- url     : https://prove2.me/submissions/c51d6bb0-3d78-4e64-9abf-a10e8e452535

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_0e.hex_7f.Thm_PositivityTheory_ThKW_Sw_hO_tr
import Theorems.hex_3c.hex_95.Thm_GlobalTheory_DualSwap_hO_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
open Formalism.IndefR.DatumF GlobalTheory.DualSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
variable {nS nT : ℕ} {JS JS' : Matrix (Fin nS) (Fin nS) E} {JT JT' : Matrix (Fin nT) (Fin nT) E}
  (hS : JS'ᵀ * JS = 1) (hT : JT'ᵀ * JT = 1) (ξ₀ : E) (ψ : AddChar (AF F) ℂ)
include hS hT
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution (x y : WOF F E nS nT) : symplOHF σ JT' JS' ξ₀ xᵀ yᵀ = symplOHF σ JS JT ξ₀ x y := by
  unfold symplOHF symplOF
  rw [hO_tr σ hS hT]
end PositivityTheory.ThKW.Sw
