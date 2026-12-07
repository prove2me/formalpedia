-- Prove2me | solution 1 for GlobalTheory.T.config_a_matched_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:03:43.196639+00:00
-- url     : https://prove2.me/submissions/ac2cc992-9cff-4eb6-817c-75eb0e8889c4

import Mathlib
import Definitions.hex_08.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedDescent
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_d4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParaSpan
import Definitions.hex_8d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedDescentStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_2a.hex_b1.Thm_GlobalTheory_IndLine_LowGen_paraSpan_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F (b + 2) a') (Rf : FinMaps F (b + 2) a'),
      IsMatched B G X om om' R Rf → paraSpan B G.M om G₁.W H' R.p = ⊤ := by
  first | exact @GlobalTheory.IndLine.LowGen.paraSpan_eq_top | exact GlobalTheory.IndLine.LowGen.paraSpan_eq_top | (intros; apply GlobalTheory.IndLine.LowGen.paraSpan_eq_top <;> assumption)
end _root_.GlobalTheory.T
