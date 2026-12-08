-- Prove2me | Theorems.hex_10.hex_65.Thm_GlobalTheory_IwaIdeals_principal_at
-- name    : GlobalTheory.IwaIdeals.principal_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:31:48.432464+00:00
-- url     : https://prove2.me/theorems/10654bb2-5aaa-5689-bcc0-e36125fab6f1
-- title:
--   Iwa Ideals: principal at
-- statement:
--   The Iwa Ideals construction uses the principal at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeHyperbolicLineIdealsAtPlace.lean#L208-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeHyperbolicLineIdealsAtPlace.lean#L208-L233

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IwaIdeals
variable {D : D7}

theorem GlobalTheory.IwaIdeals.principal_at {v : Pl D} {ε : AE D} (hεI : ε ∈ intAt D (· = v)) (hε : ∀ a, a ∈ idAt D (· = v) ↔ ε * a = a)
    (I : AddSubgroup (AE D)) (N : ℕ) (hN : 0 < N) (hI : ∀ a ∈ I, a ∈ idAt D (· = v))
    (hmod : ∀ o ∈ intAt D (· = v), ∀ a ∈ I, o * a ∈ I) (hlow : (N : AE D) * ε ∈ I)
    (hup : ∀ a ∈ I, (N : AE D) * a ∈ intAt D (· = v)) :
    ∃ α β : AE D, α ∈ idAt D (· = v) ∧ β ∈ idAt D (· = v) ∧ α * β = ε ∧
      ∀ a ∈ idAt D (· = v), a ∈ I ↔ a * β ∈ intAt D (· = v) := by sorry
