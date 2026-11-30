-- Prove2me | Theorems.hex_46.hex_8f.Thm_GlobalTheory_MemN_SelfGood_root_mem_Kur
-- name    : GlobalTheory.MemN.SelfGood.root_mem_Kur
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:57.229889+00:00
-- url     : https://prove2.me/theorems/468f655a-7500-5bf4-9c1c-25bd7312c8df
-- title:
--   Self Good: root mem Kur
-- statement:
--   The Self Good construction uses the root mem Kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemKsOfKur.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemKsOfKur.lean#L39-L40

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

theorem GlobalTheory.MemN.SelfGood.root_mem_Kur {z : Loc.Om l} {m : ℕ} (hm : 0 < m) (hlm : ¬ l ∣ m) (h : z ^ m = 1) :
    z ∈ Loc.MaximalUnramifiedExtension l := by sorry
