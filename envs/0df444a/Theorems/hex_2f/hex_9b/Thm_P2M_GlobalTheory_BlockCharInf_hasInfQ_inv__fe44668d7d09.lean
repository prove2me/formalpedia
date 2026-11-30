-- Prove2me | Theorems.hex_2f.hex_9b.Thm_P2M_GlobalTheory_BlockCharInf_hasInfQ_inv__fe44668d7d09
-- name    : P2M_GlobalTheory_BlockCharInf_hasInfQ_inv__fe44668d7d09
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:18.59412+00:00
-- url     : https://prove2.me/theorems/2f9bbb52-ef9a-5c06-a413-24ec95fa0a2e
-- title:
--   P2 M Global Theory Block Char Inf has Inf Q inv  fe44668d7d09: P2 M Global Theory Block Char Inf has Inf Q inv  fe44668d7d09
-- statement:
--   The P2 M Global Theory Block Char Inf has Inf Q inv  fe44668d7d09 construction uses the P2 M Global Theory Block Char Inf has Inf Q inv  fe44668d7d09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexHostE.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexHostE.lean#L24-L29

import Mathlib
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_e6.hex_71.Def_Formalism_LocalToGlobal_UnitaryNorms_CharShare
import Definitions.hex_00.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexHostE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.BlockCharInf
open Formalism.L2.Host Formalism.FrobeniusOrbits

theorem P2M_GlobalTheory_BlockCharInf_hasInfQ_inv__fe44668d7d09 {L I : Type} [Field L] [NumberField L] [Fintype I] {φ : I → L →+* ℂ} {χ : HChar L}
    {a : I → ℚ} (h : χ.HasInfQ φ a) : (χ⁻¹).HasInfQ φ (-a) := by sorry

alias «GlobalTheory».«BlockCharInf».«hasInfQ_inv'» := P2M_GlobalTheory_BlockCharInf_hasInfQ_inv__fe44668d7d09
