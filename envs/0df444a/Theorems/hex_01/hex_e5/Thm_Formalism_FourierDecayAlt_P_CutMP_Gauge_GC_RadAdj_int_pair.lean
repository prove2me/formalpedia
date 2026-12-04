-- Prove2me | Theorems.hex_01.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RadAdj_int_pair
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj.int_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:52:49.44966+00:00
-- url     : https://prove2.me/theorems/01e50124-3bb4-515f-be6f-fc66b4aeb0e1
-- title:
--   Rad Adj: int pair
-- statement:
--   The Rad Adj construction uses the int pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRadAdj.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRadAdj.lean#L38-L49

import Definitions.hex_21.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSCut
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj.int_pair {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Q.Glev k r (Fin.last r)) μ)
    (Θ₁ Θ₂ : Q.RadSp k r z z' π π') {c : Fin r → ℂ} (hc : c ∈ OmX r) {K : Set (Q.Mx k r)} (hK : IsCompact K)
    (hKD : K ⊆ Qx5.Dp k r z z') (v : Wq)
    (h0 : ∀ g ∈ Q.Glev k r (Fin.last r), g ∉ K →
      inner ℂ ((Θ₁ : Q.Fn k r (Wq →L[ℂ] Wp)) c g v) ((Θ₂ : Q.Fn k r (Wq →L[ℂ] Wp)) c g v) = 0) :
    Integrable (fun x : Mt k r => inner ℂ ((Θ₁ : Q.Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v)
      ((Θ₂ : Q.Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v)) μ := by sorry
