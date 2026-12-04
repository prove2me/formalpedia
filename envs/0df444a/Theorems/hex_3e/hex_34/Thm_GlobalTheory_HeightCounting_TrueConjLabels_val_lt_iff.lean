-- Prove2me | Theorems.hex_3e.hex_34.Thm_GlobalTheory_HeightCounting_TrueConjLabels_val_lt_iff
-- name    : GlobalTheory.HeightCounting.TrueConjLabels.val_lt_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:26:39.728278+00:00
-- url     : https://prove2.me/theorems/3e34aa51-a0da-5fb2-9e97-65f821544585
-- title:
--   True Conj Labels: val lt iff
-- statement:
--   The True Conj Labels construction uses the val lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSetAutWdTieLabConj.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSetAutWdTieLabConj.lean#L18-L20

import Mathlib
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LabConj
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LpUnrNegOneSpec
import Definitions.hex_b1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSetAutWdTieLabConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.TrueConjLabels
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne Pointwise
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.HeightCounting.TrueConjLabels.val_lt_iff {A B : ValuationSubring Ω} (c : Ω ≃+* Ω) (hc : ∀ x, x ∈ A ↔ c x ∈ B) (y : Ω) :
    B.valuation (c y) < 1 ↔ A.valuation y < 1 := by sorry
