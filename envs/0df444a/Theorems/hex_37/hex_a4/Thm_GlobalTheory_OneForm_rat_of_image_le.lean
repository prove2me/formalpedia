-- Prove2me | Theorems.hex_37.hex_a4.Thm_GlobalTheory_OneForm_rat_of_image_le
-- name    : GlobalTheory.OneForm.rat_of_image_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:16:55.295159+00:00
-- url     : https://prove2.me/theorems/37a4ca0a-8877-5d82-8a93-456052c3eb87
-- title:
--   One Form: rat of image le
-- statement:
--   The One Form construction uses the rat of image le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L234-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L234-L243

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)

theorem GlobalTheory.OneForm.rat_of_image_le (hinj : Function.Injective (X.iC cr b Bs.μ0))
    (h : ∀ t, ∀ y ∈ LinearMap.range (cr.toR X.zs b t), ∃ y₀ ∈ LinearMap.range (cr.toR X.zs b Bs.μ0),
      X.Θ Bs.μ0 (X.jR Bs.μ0 y₀) = X.Θ t (X.jR t y)) : X.RATmu cr b := by sorry
