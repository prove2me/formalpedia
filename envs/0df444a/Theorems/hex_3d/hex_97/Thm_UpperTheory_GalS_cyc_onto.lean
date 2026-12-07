-- Prove2me | Theorems.hex_3d.hex_97.Thm_UpperTheory_GalS_cyc_onto
-- name    : UpperTheory.GalS.cyc_onto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:22.220935+00:00
-- url     : https://prove2.me/theorems/3d9700eb-157c-5137-8754-b6111e18ddcc
-- title:
--   Gal S: cyc onto
-- statement:
--   The Gal S construction uses the cyc onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/TraceOfCharpoly.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/TraceOfCharpoly.lean#L18-L32

import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
import Definitions.hex_15.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionSetting
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZBridge
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_d7.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePrimeCompletionDegreeOneCountProof
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_0a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteChosenSet
import Definitions.hex_2f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SpanMulMem
import Definitions.hex_ac.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TraceOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.AbsoluteIrreducibilityOfTraceSpan

theorem UpperTheory.GalS.cyc_onto (D : D7) (i : D.nd.Loc) (k : Fin 2) (hl : D.nd.l i = D.host.g k) (u : ℤ_[D.nd.l i]ˣ) :
    ∃ g : GE D.nd, cycZ (F := D.host.E) (Ω := D.nd.Om) (D.nd.l i) g = u := by sorry
