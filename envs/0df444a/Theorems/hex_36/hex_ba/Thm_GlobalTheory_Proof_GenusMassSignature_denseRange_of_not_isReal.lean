-- Prove2me | Theorems.hex_36.hex_ba.Thm_GlobalTheory_Proof_GenusMassSignature_denseRange_of_not_isReal
-- name    : GlobalTheory.Proof.GenusMassSignature.denseRange_of_not_isReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:19:27.35304+00:00
-- url     : https://prove2.me/theorems/36ba2ea2-5d8f-5881-8775-6d50596ded1f
-- title:
--   Genus Mass Signature: dense Range of not is Real
-- statement:
--   The Genus Mass Signature construction uses the dense Range of not is Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GenusMassSignature.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GenusMassSignature.lean#L13-L30

import Mathlib
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_51.hex_96.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelfDualLatticeMass
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MassFormulaPositivity
import Definitions.hex_c6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.GenusMassSignature
open NumberField Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass Matrix
open scoped ComplexOrder MatrixOrder

theorem GlobalTheory.Proof.GenusMassSignature.denseRange_of_not_isReal {K : Type} [Field K] (σ : K →+* ℂ)
    (h : ¬ ComplexEmbedding.IsReal σ) : DenseRange σ := by sorry
