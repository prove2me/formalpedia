-- Prove2me | Theorems.hex_26.hex_17.Thm_GlobalTheory_CuspidalOpAssembly_trace_comp_comp_of_comp_eq_id
-- name    : GlobalTheory.CuspidalOpAssembly.trace_comp_comp_of_comp_eq_id
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:16:12.585238+00:00
-- url     : https://prove2.me/theorems/2617ba5b-ebf6-58c4-a42e-3a5426e76df0
-- title:
--   Cuspidal Op Assembly: trace comp comp of comp eq id
-- statement:
--   The Cuspidal Op Assembly construction uses the trace comp comp of comp eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspidalOperatorsVanishingRadicalIntegralsUnitary.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspidalOperatorsVanishingRadicalIntegralsUnitary.lean#L26-L44

import Mathlib
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_c0.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAutomorphicConvolutionMemCuspidalOfRadicaStatement
import Definitions.hex_da.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCuspidalMultiplicityTraceStatement
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOperatorsVanishingRadicalIntegralsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
open GlobalTheory GlobalTheory.CuspidalOpAssembly
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem GlobalTheory.CuspidalOpAssembly.trace_comp_comp_of_comp_eq_id (S : K →L[ℂ] H) (P : H →L[ℂ] K) (hPS : ∀ y, P (S y) = y)
    {T : K →L[ℂ] K} (hT : IsTraceClass T) : trace (S ∘L T ∘L P) = trace T := by sorry
