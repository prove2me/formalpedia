-- Prove2me | Theorems.hex_46.hex_5f.Thm_GlobalTheory_PMon_Ram_upperRamificationGroup_one_eq_top_of_exponent
-- name    : GlobalTheory.PMon.Ram.upperRamificationGroup_one_eq_top_of_exponent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:24:46.541847+00:00
-- url     : https://prove2.me/theorems/465f4a9d-478c-5610-85df-94572aff3f4d
-- title:
--   Ram: upper Ramification Group one eq top of exponent
-- statement:
--   The Ram construction uses the upper Ramification Group one eq top of exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperRamificationGroupOneEqTopOfExponentPrime.lean#L29-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperRamificationGroupOneEqTopOfExponentPrime.lean#L29-L62

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_0b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperRamificationGroupOneEqTopOfExponentPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.upperRamificationGroup_one_eq_top_of_exponent :
    ∀ (F M : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field M]
      [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra F M] [ValuativeExtension F M]
      [FiniteDimensional F M] [IsGalois F M] (p e : ℕ), p.Prime → 0 < e → OrdIs F p e →
      upperRamificationGroup F M 0 = ⊤ → (∀ σ : M ≃ₐ[F] M, σ ^ p = 1) → upperRamificationGroup F M 1 = ⊤ := by sorry
