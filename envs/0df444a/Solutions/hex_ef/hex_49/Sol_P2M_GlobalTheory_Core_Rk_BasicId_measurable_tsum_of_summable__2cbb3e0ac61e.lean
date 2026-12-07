-- Prove2me | solution 1 for P2M_GlobalTheory_Core_Rk_BasicId_measurable_tsum_of_summable__2cbb3e0ac61e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:46:31.968874+00:00
-- url     : https://prove2.me/submissions/6ab8dcaf-39cc-4ead-93b4-0b3ad0f1d385

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_6c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualCFrameLat
import Definitions.hex_40.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingIntegralNegligibleOrbitsEqZeroCuspFormStatement
import Definitions.hex_d6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingOpenOrbitUnfoldsToAdelicIntegralStatement
import Definitions.hex_3b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingBasicIdentityUnfolding
import Theorems.hex_f9.hex_a8.Thm_GlobalTheory_Eis_CosetConv_hasSum
import Theorems.hex_6e.hex_40.Thm_GlobalTheory_Eis_EisConv_hasSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.BasicId
open Filter Set GlobalTheory.Eis
namespace GlobalTheory.Core.Rk.BasicId
theorem _root_.solution {X I : Type} [MeasurableSpace X] [Countable I]
    (F : I → X → ℂ) (hF : ∀ i, Measurable (F i)) (hs : ∀ x, Summable fun i => F i x) :
    Measurable fun x => ∑' i, F i x :=
  measurable_of_tendsto_metrizable' (atTop : Filter (Finset I))
    (f := fun s x => ∑ i ∈ s, F i x) (fun s => Finset.measurable_sum s fun i _ => hF i)
    (tendsto_pi_nhds.2 fun x => (hs x).hasSum)
end GlobalTheory.Core.Rk.BasicId
