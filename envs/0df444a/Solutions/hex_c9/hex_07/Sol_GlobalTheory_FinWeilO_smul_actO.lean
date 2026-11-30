-- Prove2me | solution 1 for GlobalTheory.FinWeilO.smul_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:16:48.273146+00:00
-- url     : https://prove2.me/submissions/c1ba95ee-826b-41c6-a8f6-333145a62e81

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOMemFinSub
import Theorems.hex_b5.hex_11.Thm_GlobalTheory_FinWeilO_smul_mul_mul
import Theorems.hex_86.hex_5a.Thm_GlobalTheory_FinWeilO_mt_mul_inv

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
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinWeilO
open GlobalTheory.SplitScalar GlobalTheory.FinWeil
variable {D : D7}
variable {S T : HSp D}
namespace GlobalTheory.FinWeilO
theorem _root_.solution {a : AE D} {g : GA D S} {h : GA D T}
    (hg : a • mt S g = a • (1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)))
    (hh : a • mt T h = a • (1 : Matrix (Fin T.rank) (Fin T.rank) (AE D)))
    (u : WO S T) : a • actO S T g h u = a • u :=
  smul_mul_mul (mt_mul_inv S g) hg hh u
end GlobalTheory.FinWeilO
