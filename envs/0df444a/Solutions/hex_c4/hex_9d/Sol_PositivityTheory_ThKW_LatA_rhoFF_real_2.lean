-- Prove2me | solution 2 for PositivityTheory.ThKW.LatA.rhoFF_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:48:25.332088+00:00
-- url     : https://prove2.me/submissions/5953db0b-21df-4239-83c1-24855f49c1b0

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_b1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSelfOfTrivial
import Definitions.hex_1b.hex_ba.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SumFourEqTrace
import Theorems.hex_72.hex_e0.Thm_GlobalTheory_FinLatF_rhoFF_real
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
theorem _root_.solution {g : GAF σ JS} {h : GAF σ JT} (hg : g ∈ GlobalTheory.WeilPartsF.GinfCF σ JS) (hh : h ∈ GlobalTheory.WeilPartsF.GinfCF σ JT)
    (x : XFF F E nS nT) : rhoFF σ JS JT (g, h) x = x := by
  first
  | exact (GlobalTheory.FinLatF.rhoFF_real hg hh x)
  | (intros; exact (GlobalTheory.FinLatF.rhoFF_real hg hh x))
  | (apply GlobalTheory.FinLatF.rhoFF_real <;> first | assumption | infer_instance)
