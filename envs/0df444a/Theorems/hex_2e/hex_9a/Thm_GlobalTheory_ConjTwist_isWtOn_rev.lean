-- Prove2me | Theorems.hex_2e.hex_9a.Thm_GlobalTheory_ConjTwist_isWtOn_rev
-- name    : GlobalTheory.ConjTwist.isWtOn_rev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:01:42.897919+00:00
-- url     : https://prove2.me/theorems/2e9a2003-83b6-5bb9-8f2b-51be0099f495
-- title:
--   Conj Twist: is Wt On rev
-- statement:
--   The Conj Twist construction uses the is Wt On rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetTwistedConjugateIsKTypeOfReversed.lean#L121-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetTwistedConjugateIsKTypeOfReversed.lean#L121-L134

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_81.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjTwist
variable {k : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.ConjTwist.isWtOn_rev (hσ : IsURepOn (UJset (allPos k)) σ) {μ : Fin k → ℝ} {v : H}
    (hv : IsWtOn (Formalism.REAL.Kset (allPos k)) σ μ v) :
    IsWtOn (Formalism.REAL.Kset (allPos k)) σ (fun a => μ (Fin.rev a)) (σ (revMat k) v) := by sorry
