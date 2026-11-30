-- Prove2me | Theorems.hex_38.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_cc_not_mem
-- name    : Formalism.HermitianLattices.FiltrationBoundaryCriterion.PfN.cc_not_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T18:48:27.681543+00:00
-- url     : https://prove2.me/theorems/3872fc86-627c-4143-99cb-edb58abdfdb9
-- title:
--   Pf N: cc not mem
-- statement:
--   The Pf N construction uses the cc not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/DifferentIdealConditions.lean#L276-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/DifferentIdealConditions.lean#L276-L278

import Mathlib
import Definitions.hex_31.hex_dd.Def_Formalism_GL3MeanSquares_OrbitPointsDistinct
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Theorems.hex_77.hex_3a.Thm_Formalism_Q3_cc_not_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.FiltrationBoundaryCriterion
open Formalism.HermitianLattices.FiltrationBoundaryCriterion.PfN
open NumberField IntermediateField Ideal
open scoped Pointwise
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable {e q d : ℕ} {L : Type} [Field L] [NumberField L] {ζ a b : L}

theorem Formalism.HermitianLattices.FiltrationBoundaryCriterion.PfN.cc_not_mem (e : ℕ) : cc e ∉ Psi e := by sorry
