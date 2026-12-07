-- Prove2me | solution 2 for GlobalTheory.CardGLQuot.natCard_quot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:16.584685+00:00
-- url     : https://prove2.me/submissions/c61886df-1c26-41a0-b38b-9b6ef0aed24e

import Mathlib
import Definitions.hex_00.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowBlockIndicatorFromLtIff
import Definitions.hex_c6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardGLRingOfIntegersQuotientProdFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UniqueFactorizationMonoid GlobalTheory.StdLoc
noncomputable section
open GlobalTheory GlobalTheory.CardGLQuot
theorem solution {E : Type} [Field E] [NumberField E] (I : Ideal (𝓞 E)) :
    Nat.card (𝓞 E ⧸ I) = Ideal.absNorm I := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
