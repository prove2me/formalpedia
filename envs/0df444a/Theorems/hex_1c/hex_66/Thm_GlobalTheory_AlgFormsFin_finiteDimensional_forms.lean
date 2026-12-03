-- Prove2me | Theorems.hex_1c.hex_66.Thm_GlobalTheory_AlgFormsFin_finiteDimensional_forms
-- name    : GlobalTheory.AlgFormsFin.finiteDimensional_forms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:19:53.91553+00:00
-- url     : https://prove2.me/theorems/1c667f90-a4fd-5747-9663-6899cc2f697b
-- title:
--   Alg Forms Fin: finite Dimensional forms
-- statement:
--   The Alg Forms Fin construction uses the finite Dimensional forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDimensionalForms.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDimensionalForms.lean#L139-L145

import Mathlib
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AlgFormsFin

theorem GlobalTheory.AlgFormsFin.finiteDimensional_forms : ∀ (D : D7) (n : ℕ) (a : AlgWt D.host.E n), (∃ T : Finset (GAf D.host.E n), ∀ g : GAf D.host.E n, ∃ (γ : ReciprocityTheory.Aut.GQ D.host.E n) (t : GAf D.host.E n) (u : GAf D.host.E n), t ∈ T ∧ u ∈ ReciprocityTheory.Aut.Umax D.host.E n ∧ g = (γ : GAf D.host.E n) * t * u) → ∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ {f | f ∈ AFall D.host.E n a.ρ ∧ ∀ κ, Cong D.host.E n N κ → ∀ g, f (g * κ) = f g}) := by sorry
