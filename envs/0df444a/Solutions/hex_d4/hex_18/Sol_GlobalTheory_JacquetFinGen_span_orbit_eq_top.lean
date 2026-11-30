-- Prove2me | solution 1 for GlobalTheory.JacquetFinGen.span_orbit_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:04.781172+00:00
-- url     : https://prove2.me/submissions/c60c7e0a-bda1-423f-a5bd-7158f817e045

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_4c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOrbitEqTop
import Definitions.hex_ae.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedJacquetTwoBlocksFinitelyGenerated
import Theorems.hex_59.hex_09.Thm_GlobalTheory_SpanOrbitTop_span_orbit_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
open GlobalTheory GlobalTheory.JacquetFinGen
namespace GlobalTheory.JacquetFinGen
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hπ : π.IsIrreducible) {v : V} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g : G => π g v) = ⊤ := by
  first
  | exact @_root_.GlobalTheory.SpanOrbitTop.span_orbit_eq_top
  | exact _root_.GlobalTheory.SpanOrbitTop.span_orbit_eq_top
  | (apply _root_.GlobalTheory.SpanOrbitTop.span_orbit_eq_top <;> assumption)
  | (intros; apply _root_.GlobalTheory.SpanOrbitTop.span_orbit_eq_top <;> assumption)
  | (intros; apply @_root_.GlobalTheory.SpanOrbitTop.span_orbit_eq_top <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.SpanOrbitTop.span_orbit_eq_top ..)
end GlobalTheory.JacquetFinGen
