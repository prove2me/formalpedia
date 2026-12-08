-- Prove2me | Theorems.hex_19.hex_b3.Thm_GlobalTheory_CompanionTheory_IwJac_iwahori_mul_tor_mul_iwahori
-- name    : GlobalTheory.CompanionTheory.IwJac.iwahori_mul_tor_mul_iwahori
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:33:48.998539+00:00
-- url     : https://prove2.me/theorems/19b317de-c840-5474-a77a-fcf1c5a2db8c
-- title:
--   Iw Jac: iwahori mul tor mul iwahori
-- statement:
--   The Iw Jac construction uses the iwahori mul tor mul iwahori property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriDoubleCosetTorusNilpotent.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriDoubleCosetTorusNilpotent.lean#L80-L92

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_40.hex_ac.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GindikinKarpelevich_b751f5ace510dcb8
import Definitions.hex_ed.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac

theorem GlobalTheory.CompanionTheory.IwJac.iwahori_mul_tor_mul_iwahori : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) (ϖ : kˣ), ord k ϖ = 1 → ∀ x : Fin n → ℤ, StrictAnti x →
    ∀ a ∈ iwahori k (Fin n), ∀ b ∈ iwahori k (Fin n), ∃ m ∈ nO k n, ∃ c ∈ iwahori k (Fin n),
      a * tor ϖ x * b = m * tor ϖ x * c := by sorry
