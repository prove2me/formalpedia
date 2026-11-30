-- Prove2me | solution 1 for GlobalTheory.EX.KitExW.imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:53:36.271141+00:00
-- url     : https://prove2.me/submissions/c381c83e-47bb-498b-8a81-7f86d4791bbf

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
namespace GlobalTheory.EX
namespace KitExW
theorem _root_.solution {la : ℝ} {Q Q' : PtProp} (h : KitExW la Q)
    (hQ : ∀ (C : FC) (cD ch : ℝ) (p : Pt C), Val C cD ch p.L → HostArith p.D.host → p.Has Q → p.Has Q') : KitExW la Q' := by
  obtain ⟨ε0, h0, h⟩ := h
  refine ⟨ε0, h0, fun eps h1 h2 h3 => ?_⟩
  obtain ⟨CT2, C8, K0, h8, h⟩ := h eps h1 h2 h3
  refine ⟨CT2, C8, K0, h8, fun C a b c d => ?_⟩
  obtain ⟨c1, h⟩ := h C a b c d
  refine ⟨c1, fun cD hcD => ?_⟩
  obtain ⟨c2, h⟩ := h cD hcD
  refine ⟨c2, fun ch hch => ?_⟩
  obtain ⟨C5, c6, Cb, Cdg, x0, p5, p6, pb, S, h⟩ := h ch hch
  refine ⟨C5, c6, Cb, Cdg, x0, p5, p6, pb, S, fun s hs hx hm => ?_⟩
  obtain ⟨k, hk⟩ := h s hs hx hm
  exact ⟨k, fun i => ⟨hQ C cD ch _ (k.val i) (k.arith i) (hk i).1, (hk i).2⟩⟩
end KitExW
end GlobalTheory.EX
