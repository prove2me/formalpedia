-- Prove2me | Theorems.hex_23.hex_7b.Thm_GlobalTheory_MemN_SelfGood_sqrt_mem
-- name    : GlobalTheory.MemN.SelfGood.sqrt_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:51:01.702468+00:00
-- url     : https://prove2.me/theorems/237b3a79-b44c-50a1-8945-ca16f24570d8
-- title:
--   Self Good: sqrt mem
-- statement:
--   The Self Good construction uses the sqrt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemKsOfKur.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemKsOfKur.lean#L11-L37

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Definitions.hex_5d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKsOfKur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.SelfGood
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.MemN.SelfGood.sqrt_mem (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (S : IntermediateField ℚ_[l] (Loc.Om l))
    (hS : ∀ z : Loc.Om l, z ^ p = 1 → z ∈ S) (x : Loc.Om l) (hx : x ^ 2 = -(p : Loc.Om l)) : x ∈ S := by sorry
