-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BDat.locOk_locB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:39:16.429134+00:00
-- url     : https://prove2.me/submissions/01c5232e-e455-4385-9e9d-5f5165ebaa8e

import Mathlib
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_39.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesSh
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Theorems.hex_16.hex_26.Thm_Formalism_L2_SG_Pf_BDat_kaRe_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB
open scoped ENNReal
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDat
variable (D : D7)
namespace Formalism.L2.SG.Pf.BDat
theorem _root_.solution {Ch Cg b : ℝ} (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (W : LocW D.R.k D.R.rS)
    (A : LocS W) (hW : GoodW D τ w w' θ W) (hA : GoodS D (lamD D τ) A) (hT : 0 < Tr D w) (hT' : 0 < Tr D w')
    (hka : 0 < Formalism.MainNotions.S.Bridge.kaS D) (hv : 0 < D.host.v) (hθ : 0 < θ)
    (hS : StdHyp Ch Cg D.R.k D.R.rS (epsSH D.R) (lamD D τ) (uS D w τ) (uS D w' τ) (Tr D w) (Tr D w')
      (Formalism.MainNotions.S.Bridge.kaS D) b)
    (hF : 1 ≤ Tr D w * Formalism.MainNotions.S.Bridge.kaS D ^ (2 * D.R.rS))
    (hF' : 1 ≤ Tr D w' * Formalism.MainNotions.S.Bridge.kaS D ^ (2 * D.R.rS)) :
    LocOk D Ch Cg (locB D τ w w' θ W (lamD D τ) A hW hA hT hT') (lamSH D.R (D.hc τ)) (kaRe D) b (kaRe D) := by
  have hz : Formalism.QuantumDeterminants.Tz D.R.k D.R.rS W.z = Tr D w := hW.2.2.2.2.1
  have hz' : Formalism.QuantumDeterminants.Tz D.R.k D.R.rS W.z' = Tr D w' := hW.2.2.2.2.2.1
  have hkk : kaRe D / kaRe D = 1 := by rw [kaRe_eq]; exact div_self hka.ne'
  refine ⟨one_le_k D, rfl, ?_, ?_, ENNReal.ofReal_ne_top, ?_, ?_, ?_⟩
  · show Formalism.MainNotions.S.cOfDpsi ((Formalism.MainNotions.S.Bridge.kaS D : ℝ) : ℂ) = Formalism.MainNotions.S.cOfDpsi ((kaRe D : ℝ) : ℂ)
    rw [kaRe_eq]
  · show 0 < ENNReal.ofReal ((2 * D.host.v) ^ (-((D.R.rS : ℝ) * D.R.k)) * θ)
    exact ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hθ)
  · show StdHyp Ch Cg D.R.k D.R.rS (epsSH D.R) (lamD D τ) (uS D w τ) (uS D w' τ)
      (Formalism.QuantumDeterminants.Tz D.R.k D.R.rS W.z * (kaRe D / kaRe D) ^ (2 * D.R.rS))
      (Formalism.QuantumDeterminants.Tz D.R.k D.R.rS W.z' * (kaRe D / kaRe D) ^ (2 * D.R.rS)) (kaRe D) b
    rw [hkk, one_pow, mul_one, mul_one, hz, hz', kaRe_eq]
    exact hS
  · show 1 ≤ Formalism.QuantumDeterminants.Tz D.R.k D.R.rS W.z * kaRe D ^ (2 * D.R.rS)
    rw [hz, kaRe_eq]; exact hF
  · show 1 ≤ Formalism.QuantumDeterminants.Tz D.R.k D.R.rS W.z' * kaRe D ^ (2 * D.R.rS)
    rw [hz', kaRe_eq]; exact hF'
end Formalism.L2.SG.Pf.BDat
