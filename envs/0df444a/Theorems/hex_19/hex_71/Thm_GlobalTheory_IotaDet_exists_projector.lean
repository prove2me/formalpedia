-- Prove2me | Theorems.hex_19.hex_71.Thm_GlobalTheory_IotaDet_exists_projector
-- name    : GlobalTheory.IotaDet.exists_projector
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:43:03.430414+00:00
-- url     : https://prove2.me/theorems/19712e6e-4da9-54dc-85ac-7e3f4b294d4e
-- title:
--   Iota Det: exists projector
-- statement:
--   The Iota Det construction uses the exists projector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L477-L536
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L477-L536

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.exists_projector : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ]
      [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (τ : Λ →+* O),
      (∀ c : ℤ_[p], τ (algebraMap ℤ_[p] Λ c) = GlobalTheory.Sandwich.padicToO p O c) →
      ∃ (a : Λ) (P : Polynomial C), ∀ (h : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O),
        (ρ 1 = 1) → (∀ x y, ρ (x * y) = ρ x * ρ y) → (∀ x y, ρ (x + y) = ρ x + ρ y) →
        (∀ c : ℤ_[p], ρ (algebraMap ℤ_[p] Λ c) = GlobalTheory.Sandwich.padicToO p O c • (1 : Matrix (Fin h) (Fin h) O)) →
        ∀ u : Fin h → C,
          Matrix.toLin' (Polynomial.aeval ((ρ a).map (algebraMap O C)) P) u ∈ GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.eig C ρ τ ∧
          (u ∈ GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.eig C ρ τ → Matrix.toLin' (Polynomial.aeval ((ρ a).map (algebraMap O C)) P) u = u) := by sorry
