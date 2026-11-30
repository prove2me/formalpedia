-- Prove2me | Theorems.hex_1b.hex_f0.Thm_GlobalTheory_TwistedSelmerCompare_natCast_mem_maximalIdeal
-- name    : GlobalTheory.TwistedSelmerCompare.natCast_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:18:59.087876+00:00
-- url     : https://prove2.me/theorems/1bf09920-6b27-44e2-9403-001ad1c1667c
-- title:
--   Twisted Selmer Compare: nat Cast mem maximal Ideal
-- statement:
--   The Twisted Selmer Compare construction uses the nat Cast mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CrystallineCocycleTransportConjugation.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CrystallineCocycleTransportConjugation.lean#L12-L20

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_76.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistedTriples
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistedSelmerCompare

theorem GlobalTheory.TwistedSelmerCompare.natCast_mem_maximalIdeal {l : ℕ} [Fact l.Prime] (O : Type) [CommRing O] [IsLocalRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] : (l : O) ∈ IsLocalRing.maximalIdeal O := by sorry
