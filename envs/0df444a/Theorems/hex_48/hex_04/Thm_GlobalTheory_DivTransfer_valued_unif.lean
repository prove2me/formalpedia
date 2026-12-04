-- Prove2me | Theorems.hex_48.hex_04.Thm_GlobalTheory_DivTransfer_valued_unif
-- name    : GlobalTheory.DivTransfer.valued_unif
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:05.663306+00:00
-- url     : https://prove2.me/theorems/480446ef-15a2-523a-b0e8-61a5d0cdfee1
-- title:
--   Div Transfer: valued unif
-- statement:
--   The Div Transfer construction uses the valued unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L209-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L209-L220

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
open IsDedekindDomain NumberField

theorem GlobalTheory.DivTransfer.valued_unif {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {ϖ : 𝓞 E}
    (h1 : ϖ ∈ w.asIdeal) (h2 : ϖ ∉ w.asIdeal ^ 2) :
    Valued.v (algebraMap E (w.adicCompletion E) (ϖ : E)) = WithZero.exp (-1 : ℤ) := by sorry
