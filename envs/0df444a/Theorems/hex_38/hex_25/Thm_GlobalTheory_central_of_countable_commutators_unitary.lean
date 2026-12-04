-- Prove2me | Theorems.hex_38.hex_25.Thm_GlobalTheory_central_of_countable_commutators_unitary
-- name    : GlobalTheory.central_of_countable_commutators_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:31.453098+00:00
-- url     : https://prove2.me/theorems/38256948-bea2-5874-b5bb-8b517bb27206
-- title:
--   Global Theory: central of countable commutators unitary
-- statement:
--   The Global Theory construction uses the central of countable commutators unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOfCountableCommutatorsUnitary.lean#L50-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOfCountableCommutatorsUnitary.lean#L50-L76

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_51.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOfCountableCommutatorsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.central_of_countable_commutators_unitary :
    ∀ (n : ℕ) (J a : Matrix (Fin n) (Fin n) ℂ) (S : Set (Matrix (Fin n) (Fin n) ℂ)), Jᴴ = J → IsUnit J.det → IsUnit a.det → S.Countable → (∀ X ∈ {X : Matrix (Fin n) (Fin n) ℂ | Xᴴ * J + J * X = 0}, ∀ t : ℝ, NormedSpace.exp (t • X) * a * NormedSpace.exp (-(t • X)) * a⁻¹ ∈ S) → ∀ u, u * a = a * u := by sorry
