-- Prove2me | solution 1 for GlobalTheory.SumHecke.splitLaw_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:51:45.150688+00:00
-- url     : https://prove2.me/submissions/b12d90b0-0dac-472a-8bb6-1d396384b19b

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentComponentOfGroupElement
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilOperatorIdempotentSumVacuumNormalisedSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SumHecke
open GlobalTheory.SplitScalar GlobalTheory.SplitHecke
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
theorem solution : SplitLaw ψ χS χT om (0 : AE D) := by
  intro g x hg hx
  have h1 : g = 1 := by
    refine Subtype.ext (Units.ext ?_)
    show mt S g = 1
    rw [← sub_eq_zero]
    ext i j
    rw [← hg i j, RingHom.map_zero, add_zero, zero_mul, Matrix.zero_apply]
  have h2 : x = 1 := Units.ext (by rw [show (x : AE D) = _ from hx, zero_mul, zero_add, sub_zero, Units.val_one])
  subst h1 h2
  refine ⟨1, one_pos, fun ℓ _ f _ => ?_⟩
  rw [show ((1 : GA D S), (1 : GA D T)) = 1 from rfl, map_one, splitFacO, map_one, map_one, inv_one, mul_one]
  simp
