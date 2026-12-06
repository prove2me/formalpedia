-- Prove2me | Theorems.hex_24.hex_a3.Thm_GlobalTheory_TrMultEnd_trCusp_of_steps
-- name    : GlobalTheory.TrMultEnd.trCusp_of_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:16:50.535522+00:00
-- url     : https://prove2.me/theorems/24a3da37-8eeb-5561-85f5-9cdbf28009d8
-- title:
--   Tr Mult End: tr Cusp of steps
-- statement:
--   The Tr Mult End construction uses the tr Cusp of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceInputsImplyCuspidalTrace.lean#L101-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceInputsImplyCuspidalTrace.lean#L101-L214

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_4f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliarySplitPlaceNotMemFinsetStatement
import Definitions.hex_4d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactLevelSphericalOffTypesStatement
import Definitions.hex_25.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictedProductHaarGivenFiniteFactorsStatement
import Definitions.hex_a6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestFunctionsTransportLocalLatticeIsometriesStatement
import Definitions.hex_6a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPureTensorsProductMeasureFiniteAdelicStatement
import Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunctStatement
import Definitions.hex_8c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RepresentationTransportTopGroupEquivStatement
import Definitions.hex_09.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInequivalentRepresentativesThroughMemberStatement
import Definitions.hex_a6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceInputsImplyCuspidalTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TrMultEnd
set_option maxHeartbeats 1000000

theorem GlobalTheory.TrMultEnd.trCusp_of_steps (hP : GlobalTheory.Published.PseudoCoefficientUpq) (hF : SpecFin) (hT : SpecTrace) (hS : Separation)
    (hE : TraceEq) : TRCusp := by sorry
