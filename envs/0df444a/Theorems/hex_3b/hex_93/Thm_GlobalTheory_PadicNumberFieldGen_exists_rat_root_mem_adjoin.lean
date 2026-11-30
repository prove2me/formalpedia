-- Prove2me | Theorems.hex_3b.hex_93.Thm_GlobalTheory_PadicNumberFieldGen_exists_rat_root_mem_adjoin
-- name    : GlobalTheory.PadicNumberFieldGen.exists_rat_root_mem_adjoin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:48:47.277549+00:00
-- url     : https://prove2.me/theorems/3b935cf7-6efa-58cc-ad60-d89782cd40ef
-- title:
--   Padic Number Field Gen: exists rat root mem adjoin
-- statement:
--   The Padic Number Field Gen construction uses the exists rat root mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNumberFieldAdjoinEq.lean#L10-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNumberFieldAdjoinEq.lean#L10-L50

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_86.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumberFieldAdjoinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.PadicNumberFieldGen
open Polynomial IntermediateField

theorem GlobalTheory.PadicNumberFieldGen.exists_rat_root_mem_adjoin (l : ℕ) [Fact l.Prime] (α : PadicAlgCl l) :
    ∃ β : PadicAlgCl l, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = (minpoly ℚ_[l] α).natDegree ∧
      aeval β g = 0 ∧ α ∈ ℚ_[l]⟮β⟯ := by sorry
