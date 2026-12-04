-- Prove2me | solution 1 for GlobalTheory.ConjDatum.redM_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:20.546483+00:00
-- url     : https://prove2.me/submissions/68f38f21-2041-444b-9110-4d14e18a3d82

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_da.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelFourierTransformAutAndHomogeneous
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ce.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjFourierCoefficientsConjugateTuples
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConjDatum
variable {D : D7}
namespace GlobalTheory.ConjDatum
theorem _root_.solution (PP : Pl D.host.E) {b a : ℕ} {N : Matrix (Fin b) (Fin a) (EAf D)} (hN : IsIntM N) (m : ℕ) :
    redM PP (m • N) = (m : kP PP) • redM PP N := by
  funext i j
  have h : (m • N) i j ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := nsmul_mem (hN i j) m
  show redM PP (m • N) i j = (m : kP PP) * redM PP N i j
  unfold redM
  rw [dif_pos h, dif_pos (hN i j), ← nsmul_eq_mul]
  exact (resS D.host.F PP).toAddMonoidHom.map_nsmul m ⟨N i j, hN i j⟩
end GlobalTheory.ConjDatum
