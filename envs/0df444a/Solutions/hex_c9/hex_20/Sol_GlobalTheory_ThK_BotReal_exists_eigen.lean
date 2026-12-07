-- Prove2me | solution 1 for GlobalTheory.ThK.BotReal.exists_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:25:17.698034+00:00
-- url     : https://prove2.me/submissions/d7bf2ce8-ff87-475f-ac97-214e628ae2e9

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_79.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzEqOfIntegralsEq
import Definitions.hex_08.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodFirst
import Theorems.hex_a0.hex_2d.Thm_GlobalTheory_RealLift_Main_i_gen
import Theorems.hex_99.hex_9b.Thm_GlobalTheory_RealLift_Main_i_harm
import Theorems.hex_8d.hex_54.Thm_GlobalTheory_RealLift_Main_i_quot
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.BotReal
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.RealLift.Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThK.BotReal
theorem _root_.solution {P Q R S : ℕ} {x : ℚ} (h : HasForm P Q R S x) :
    ∃ f : Formalism.BasicNotions.TH.Pol P Q R S, f ≠ 0 ∧ ∀ Y, IsKC Y → fockAct1 P Q R S Y f = ((x : ℂ) * Y.trace) • f := by
  obtain ⟨M, pr, hM, hMn⟩ := i_quot P Q R S _ 0 h
  obtain ⟨μ, -, v, hv, -⟩ := i_gen _ _ _ _ _ _ M pr hM hMn
  obtain ⟨f, -, h1, h2⟩ := i_harm _ _ _ _ _ _ M pr hM _ v hv
  exact ⟨f, h2.1, h1⟩
end GlobalTheory.ThK.BotReal
