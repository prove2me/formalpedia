-- Prove2me | Theorems.hex_38.hex_b9.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_rotM_eq
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.rotM_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:06.121321+00:00
-- url     : https://prove2.me/theorems/38b9947f-d0de-597a-9d42-9af11f203b57
-- title:
--   RRMat: rot M eq
-- statement:
--   The RRMat construction uses the rot M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L51-L52

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.rotM_eq (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (E : M.Ty P → (Wq →L[ℂ] Wp)) (φ : ℝ) (ρ ρ' : M.Ty P) :
    rotM P Bs.z Bs.z' Bs.π Bs.π' E φ ρ ρ' = inner ℂ (B.hsVec (E ρ)) (B.hsVec (rotA P Bs φ (E ρ'))) := by sorry
