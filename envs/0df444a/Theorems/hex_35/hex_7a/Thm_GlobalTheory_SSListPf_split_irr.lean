-- Prove2me | Theorems.hex_35.hex_7a.Thm_GlobalTheory_SSListPf_split_irr
-- name    : GlobalTheory.SSListPf.split_irr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:59:37.758733+00:00
-- url     : https://prove2.me/theorems/357a465d-951d-5989-98ef-f2da206f6d82
-- title:
--   SSList Pf: split irr
-- statement:
--   The SSList Pf construction uses the split irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleConstituentsCharpolyProduct.lean#L103-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleConstituentsCharpolyProduct.lean#L103-L130

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleConstituentsCharpolyProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSListPf
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial GlobalTheory.StringRepresentationDecomposition
open scoped Matrix
variable {Γ : Type} [Group Γ] {K : Type} [Field K]

theorem GlobalTheory.SSListPf.split_irr {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Γ →* Module.End K V) (hV : 0 < Module.finrank K V)
    (hirr : ∀ W : Submodule K V, AInv ρ W → W = ⊥ ∨ W = ⊤) : Split ρ := by sorry
