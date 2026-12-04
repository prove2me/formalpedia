-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Orth.pr_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:17:28.467203+00:00
-- url     : https://prove2.me/submissions/07e678d3-b0fe-44a9-8ead-cd09b0b1b8c3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_d9.hex_01.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsCochain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Orth
variable {Qp : Type} [Field Qp] {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    (P : V →ₗ[LL] V' →ₗ[LL] LL) (R : Type) [CommRing R] [Algebra Qp R]
variable {R}
namespace PositivityTheory.LocalTateOrthogonality.Orth
theorem _root_.solution (v : V) (r : R) (v' : V') (r' : R) :
    pr P R (v ⊗ₜ[Qp] r) (v' ⊗ₜ[Qp] r') = P v v' ⊗ₜ[Qp] (r * r') := rfl
end PositivityTheory.LocalTateOrthogonality.Orth
