-- Prove2me | Theorems.hex_1e.hex_0d.Thm_GlobalTheory_T_cm_lattice_image_discrete
-- name    : GlobalTheory.T.cm_lattice_image_discrete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:38:59.168069+00:00
-- url     : https://prove2.me/theorems/1e0da4d5-8658-51b6-9fce-22e217a1a496
-- title:
--   T: cm lattice image discrete
-- statement:
--   The T construction uses the cm lattice image discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeImageDiscreteStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeImageDiscreteStatement.lean#L9-L12

import Mathlib
import Definitions.hex_c8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageDiscrete
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_09.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageDiscreteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_lattice_image_discrete : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ), IsCMType φ →
    ∀ (n : ℕ) (e : Fin n ≃ I) (L : Submodule (OF E) E), (∃ N : ℕ, 0 < N ∧ ∀ x ∈ L, IsIntegral ℤ ((N : E) * x)) →
    ∀ (Λ : Submodule ℤ (Fin n → ℂ)), (∀ w, w ∈ Λ ↔ ∃ x ∈ L, w = fun j ↦ φ (e j) x) → DiscreteTopology Λ := by sorry
