-- Prove2me | Theorems.hex_39.hex_7a.Thm_GlobalTheory_PadicH2Separated_continuous_of_reductions
-- name    : GlobalTheory.PadicH2Separated.continuous_of_reductions
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:33:40.76115+00:00
-- url     : https://prove2.me/theorems/397a035a-db0d-4627-a49b-b6092b558768
-- title:
--   Padic H2 Separated: continuous of reductions
-- statement:
--   The Padic H2 Separated construction uses the continuous of reductions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicCoboundaryOfDivisible.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicCoboundaryOfDivisible.lean#L21-L36

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.PadicH2Separated

theorem GlobalTheory.PadicH2Separated.continuous_of_reductions {l : ℕ} [Fact l.Prime] {X : Type} [TopologicalSpace X]
    (b : X → ℤ_[l]) (hb : ∀ s : ℕ, Continuous fun x => PadicInt.toZModPow (s + 1) (b x)) :
    Continuous b := by sorry
