-- Prove2me | solution 1 for GlobalTheory.T.continuous_restrictedHeisenbergWeilTranslate_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:39:53.621553+00:00
-- url     : https://prove2.me/submissions/244856d5-7957-437e-b7fe-bbb59d17fea7

import Mathlib
import Definitions.hex_ca.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRestrictedHeisenbergWeilTranslateAtZer
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_fe.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRestrictedHeisenbergWeilTranslateAtZerStatement
import Theorems.hex_c2.hex_ea.Thm_GlobalTheory_ResHeisCont_continuous_res_heisO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), IsIsoSplit V V' C B → ∀ (ψ : AddChar (AF D.host.F) ℂ) (χS χT : (AE D)ˣ →* Circle) (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsWeilDatumO ψ V W χS χT ω → ∀ (μ : Measure (Mx D W.rank r)) (𝓨 : Set (Mx D W.rank r)), IsCovolOne (ratMx D W.rank r) μ 𝓨 → ∀ f, IsThetaFunO ψ V W f → ∀ u : WO V W, Continuous fun p : GA D V × GA D W => res V V' W C B μ 𝓨 (heisO ψ V W u (ω p f)) 0 := by
  first | exact @GlobalTheory.ResHeisCont.continuous_res_heisO | exact GlobalTheory.ResHeisCont.continuous_res_heisO | (intros; apply GlobalTheory.ResHeisCont.continuous_res_heisO <;> assumption)
end _root_.GlobalTheory.T
