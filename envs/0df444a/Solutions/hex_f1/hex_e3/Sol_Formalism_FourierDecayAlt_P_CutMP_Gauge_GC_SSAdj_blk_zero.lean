-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj.blk_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:48:41.138222+00:00
-- url     : https://prove2.me/submissions/aaeec174-9e03-4069-a312-4cb2884cbc5c

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_63.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdj
import Theorems.hex_1a.hex_aa.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_block_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdjH
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π'}
  {d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj
theorem _root_.solution (hRel : d.Rel) {l : ℕ} {ρ ρ' : M.Ty P} (hU : ¬ M.Up P l ρ ρ')
    (Z : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') :
    (NO.Pj d ρ').1 ((d.SS l).1 ((NO.Pj d ρ).1 Z)) = 0 := by
  have h : (NO.Pj d ρ' * d.SS l * NO.Pj d ρ).1 Z = (0 : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')).1 Z :=
    congrArg (fun p : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') => p.1 Z) (NO.block_zero hRel hU)
  exact h
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj
