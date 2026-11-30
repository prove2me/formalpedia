-- Prove2me | Theorems.hex_10.hex_de.Thm_GlobalTheory_HkGoodStable_hkF_mem_V0
-- name    : GlobalTheory.HkGoodStable.hkF_mem_V0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:04:37.573426+00:00
-- url     : https://prove2.me/theorems/10dea1c8-4b89-506a-82c2-e2f4bbc850cd
-- title:
--   Hk Good Stable: hk F mem V0
-- statement:
--   The Hk Good Stable construction uses the hk F mem V0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckePreservesGoodPart.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckePreservesGoodPart.lean#L11-L34

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_ed.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePreservesGoodPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open scoped TensorProduct
open GlobalTheory GlobalTheory.HkGoodStable

theorem GlobalTheory.HkGoodStable.hkF_mem_V0 : ∀ (D : D7), CommG D → ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b k P, HkIdx i k P →
    ∀ x ∈ V0 D.nexp i j b, D.nexp.hkF i j b k P x ∈ V0 D.nexp i j b := by sorry
