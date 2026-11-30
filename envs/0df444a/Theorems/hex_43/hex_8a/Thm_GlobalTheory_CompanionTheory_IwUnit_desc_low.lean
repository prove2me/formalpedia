-- Prove2me | Theorems.hex_43.hex_8a.Thm_GlobalTheory_CompanionTheory_IwUnit_desc_low
-- name    : GlobalTheory.CompanionTheory.IwUnit.desc_low
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:18.146882+00:00
-- url     : https://prove2.me/theorems/438af7e4-6032-5098-b8a8-b50f44e03b3e
-- title:
--   Iw Unit: desc low
-- statement:
--   The Iw Unit construction uses the desc low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L259-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L259-L271

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ϖ : L} {σ : L →+* L}

theorem GlobalTheory.CompanionTheory.IwUnit.desc_low
    (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    {x : GU σ n} (hx : x ∈ IwU σ n) :
    ∃ a ∈ IwU σ n ⊓ lowSub.subgroupOf (GU σ n), ∃ b ∈ IwU σ n ⊓ diagSub.subgroupOf (GU σ n),
      ∃ c ∈ IwU σ n ⊓ upSub.subgroupOf (GU σ n), x = a * b * c := by sorry
