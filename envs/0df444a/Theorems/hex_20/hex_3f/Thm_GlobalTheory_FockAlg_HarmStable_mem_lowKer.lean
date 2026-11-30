-- Prove2me | Theorems.hex_20.hex_3f.Thm_GlobalTheory_FockAlg_HarmStable_mem_lowKer
-- name    : GlobalTheory.FockAlg.HarmStable.mem_lowKer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:11:00.745054+00:00
-- url     : https://prove2.me/theorems/203f40fe-496f-455a-9607-8bf07ba4768d
-- title:
--   Harm Stable: mem low Ker
-- statement:
--   The Harm Stable construction uses the mem low Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicsGradedCompactStable.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicsGradedCompactStable.lean#L62-L65

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable
variable {σ : Type}

theorem GlobalTheory.FockAlg.HarmStable.mem_lowKer {ι : Type} {A : ι → Module.End ℂ (MvPolynomial σ ℂ)} {c : ι → Prop}
    {P : MvPolynomial σ ℂ} : P ∈ lowKer A c ↔
      ∀ Z, c Z → ∀ d, homogeneousComponent d (A Z (homogeneousComponent (d + 2) P)) = 0 := by sorry
