-- Prove2me | Theorems.hex_36.hex_30.Thm_GlobalTheory_NbVec_exists_sub_mul
-- name    : GlobalTheory.NbVec.exists_sub_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:03:18.686056+00:00
-- url     : https://prove2.me/theorems/3630f90e-a42e-5676-9ce6-99c980405eb0
-- title:
--   Nb Vec: exists sub mul
-- statement:
--   The Nb Vec construction uses the exists sub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L49-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L49-L66

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NbVec
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.NbVec.exists_sub_mul {P : Ideal (𝓞 K)} (hP : P.IsMaximal) (hP0 : P ≠ ⊥) {θ η : K}
    (h : ∀ p ∈ P, (p : K) * θ ∈ (algebraMap (𝓞 K) K).range) (hθ : θ ∉ (algebraMap (𝓞 K) K).range)
    (hη : ∀ p ∈ P, (p : K) * η ∈ (algebraMap (𝓞 K) K).range) :
    ∃ u : 𝓞 K, η - (u : K) * θ ∈ (algebraMap (𝓞 K) K).range := by sorry
