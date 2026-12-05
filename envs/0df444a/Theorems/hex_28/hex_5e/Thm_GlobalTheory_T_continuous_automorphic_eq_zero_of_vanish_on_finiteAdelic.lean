-- Prove2me | Theorems.hex_28.hex_5e.Thm_GlobalTheory_T_continuous_automorphic_eq_zero_of_vanish_on_finiteAdelic
-- name    : GlobalTheory.T.continuous_automorphic_eq_zero_of_vanish_on_finiteAdelic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:25:15.36448+00:00
-- url     : https://prove2.me/theorems/285e7277-9437-57f5-a28f-03943febabd8
-- title:
--   T: continuous automorphic eq zero of vanish on finite Adelic
-- statement:
--   The T construction uses the continuous automorphic eq zero of vanish on finite Adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAutomorphicEqZeroOfVanishOnFiniteAdeliStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAutomorphicEqZeroOfVanishOnFiniteAdeliStatement.lean#L11-L12

import Mathlib
import Definitions.hex_c4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAutomorphicEqZeroOfVanishOnFiniteAdeli
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_48.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAutomorphicEqZeroOfVanishOnFiniteAdeliStatement
import Theorems.hex_68.hex_57.Thm_GlobalTheory_Adopt_continuous_automorphic_eq_zero_of_vanish_on_finiteAdelic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_automorphic_eq_zero_of_vanish_on_finiteAdelic : ∀ (D : D7) (V : HSp D) (φ : GA D V → ℂ), (∀ τ, (gramAt D V τ).PosDef) → Continuous φ → (∀ γ ∈ GQ V, ∀ h, φ (γ * h) = φ h) → (∀ h ∈ GfC V, φ h = 0) → ∀ h, φ h = 0 := by sorry
