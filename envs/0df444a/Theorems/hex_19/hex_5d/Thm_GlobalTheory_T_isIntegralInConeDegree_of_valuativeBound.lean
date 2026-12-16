-- Prove2me | Theorems.hex_19.hex_5d.Thm_GlobalTheory_T_isIntegralInConeDegree_of_valuativeBound
-- name    : GlobalTheory.T.isIntegralInConeDegree_of_valuativeBound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T16:11:32.640993+00:00
-- url     : https://prove2.me/theorems/195d532e-40e9-55dd-95fb-e444ce801a54
-- title:
--   T: is Integral In Cone Degree of valuative Bound
-- statement:
--   The T construction uses the is Integral In Cone Degree of valuative Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralInConeDegreeOfValuativeBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralInConeDegreeOfValuativeBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralInConeDegreeOfValuativeBound
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_fe.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralInConeDegreeOfValuativeBoundStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp GlobalTheory.DegVal GlobalTheory.CovTop ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegralInConeDegree_of_valuativeBound : ∀ (K V Ω : Type) [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω] (ev : V →ₗ[K] Ω), CharZero K → FiniteDimensional K V → (⊤ : IntermediateField K Ω).FG → ∀ (τ : ℕ) (t : Ω), ValBound ev τ t → IsIntDeg ev τ t := by sorry
