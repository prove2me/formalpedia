-- Prove2me | solution 1 for GlobalTheory.TypeDim.evAt_parab_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:32:15.861567+00:00
-- url     : https://prove2.me/submissions/4a3399f8-7565-420f-9569-369a9062aa32

import Mathlib
import Definitions.hex_e3.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DepthZeroGoodLines
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Theorems.hex_48.hex_8b.Thm_GlobalTheory_TypeDim_evAt_parab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r t : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {σ : Representation ℂ (GL (Fin r) k) V} {χW χV : kˣ →* ℂˣ}
namespace GlobalTheory.TypeDim
theorem _root_.solution (p : parab k (part r t)) (g : GL (Fin (r + t)) k) (f : LiftSp t σ χW χV)
    (h : evAt t σ χW χV (p * g) f ≠ 0) : evAt t σ χW χV g f ≠ 0 := by
  intro hg
  apply h
  rw [evAt_parab, hg, map_zero, smul_zero]
end GlobalTheory.TypeDim
