-- Prove2me | Theorems.hex_05.hex_79.Thm_GlobalTheory_SSListPf_charpoly_matRep
-- name    : GlobalTheory.SSListPf.charpoly_matRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:23:23.936304+00:00
-- url     : https://prove2.me/theorems/0579c425-731a-4229-96eb-35bf1771f176
-- title:
--   SSList Pf: charpoly mat Rep
-- statement:
--   The SSList Pf construction uses the charpoly mat Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleConstituentsCharpolyProduct.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleConstituentsCharpolyProduct.lean#L54-L57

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

theorem GlobalTheory.SSListPf.charpoly_matRep {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {m : ℕ}
    (ρ : Γ →* Module.End K V) (b : Module.Basis (Fin m) K V) (g : Γ) :
    ((matRep ρ b g : GL _ _) : Matrix (Fin m) (Fin m) K).charpoly = (ρ g).charpoly := by sorry
