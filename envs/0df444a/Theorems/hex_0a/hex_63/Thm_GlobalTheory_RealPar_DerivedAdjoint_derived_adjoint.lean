-- Prove2me | Theorems.hex_0a.hex_63.Thm_GlobalTheory_RealPar_DerivedAdjoint_derived_adjoint
-- name    : GlobalTheory.RealPar.DerivedAdjoint.derived_adjoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:32:45.101217+00:00
-- url     : https://prove2.me/theorems/0a63d642-7784-499f-9f00-4e5013dda2b2
-- title:
--   Derived Adjoint: derived adjoint
-- statement:
--   The Derived Adjoint construction uses the derived adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L60-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L60-L110

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.DerivedAdjoint
variable {p q : ℕ}

theorem GlobalTheory.RealPar.DerivedAdjoint.derived_adjoint : ∀ (p q : ℕ) (T : GrpData p q) (πU : URep T) (M : GKMod p q) (j : M.V →ₗ[ℂ] πU.H), (∀ Y ∈ upq p q, ∀ x, HasDerivAt (fun t : ℝ => πU.π (T.expt (t • Y)) (j x)) (j (M.act Y x)) 0) → (∀ Z x y, inner ℂ (j (M.act Z x)) (j y) = inner ℂ (j x) (j (M.act (adjZ Z) y))) := by sorry
