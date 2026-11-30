-- Prove2me | solution 1 for GlobalTheory.RealWeil.enorm_sq_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:13:53.302223+00:00
-- url     : https://prove2.me/submissions/639eb8d4-5224-4c8c-b207-643cc6336978

import Mathlib
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_0e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSetStatement
import Definitions.hex_0f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitianStatement
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms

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
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
open GlobalTheory GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.RealWeil
theorem _root_.solution {E : Type} [NormedAddCommGroup E] {a b : E} : ‖a‖ₑ ^ 2 = ‖b‖ₑ ^ 2 ↔ ‖a‖ = ‖b‖ := by
  rw [(ENNReal.pow_right_strictMono two_ne_zero).injective.eq_iff, enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_inj,
    ← NNReal.coe_inj, coe_nnnorm, coe_nnnorm]
end GlobalTheory.RealWeil
