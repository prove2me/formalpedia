-- Prove2me | Theorems.hex_38.hex_5e.Thm_GlobalTheory_SegmentClass_embeds_iff
-- name    : GlobalTheory.SegmentClass.embeds_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:42:52.16561+00:00
-- url     : https://prove2.me/theorems/385eb4d9-9ea6-5135-a532-7811710475df
-- title:
--   Segment Class: embeds iff
-- statement:
--   The Segment Class construction uses the embeds iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ZelevinskySegmentClassExistsForEveryPlacing.lean#L87-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ZelevinskySegmentClassExistsForEveryPlacing.lean#L87-L102

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_58.hex_43.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GrothendieckRingPolynomial
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_b6.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskySegmentClassExistsForEveryPlacing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open scoped TensorProduct
open GlobalTheory GlobalTheory.SegmentClass
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (h : GlobalTheory.Published.SegmentRepresentation)
include h

theorem GlobalTheory.SegmentClass.embeds_iff (Δ : Segment k) (σ : IrrRep (GL (Fin Δ.d) k)) (hσ : σ.cl = Δ.start)
    (e : (Σ _ : Fin Δ.len, Fin Δ.d) ≃ Fin (Δ.len * Δ.d)) (π : IrrRep (GL (Fin (Δ.len * Δ.d)) k)) :
    (∃ φ : π.ρ.IntertwiningMap (multiProd e (segTerm σ.ρ Δ.len)), Function.Injective φ) ↔
      Nonempty (π.ρ.Equiv (segIrr h Δ).ρ) := by sorry
