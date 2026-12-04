-- Prove2me | Theorems.hex_1e.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBE_slice_level_zero_compact_support
-- name    : Formalism.FourierDecayAlt.P.PBE.slice_level_zero_compact_support
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:43.746051+00:00
-- url     : https://prove2.me/theorems/1e7ba632-d27a-5692-a017-d2bb73c0d9be
-- title:
--   PBE: slice level zero compact support
-- statement:
--   The PBE construction uses the slice level zero compact support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceCompactSupportCoefficient.lean#L234-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceCompactSupportCoefficient.lean#L234-L262

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.PBE.slice_level_zero_compact_support (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (T : D.LevTower k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (hF : KB.CptCoef T.base F)
    (hi : 0 ≤ r) (w : List C.Letter) (p : C.LPt) (hc : r - 0 = r - D.ptSize p)
    (hp : D.IsLocPt p 0) (a : Wd.Ix (Fin w.length)) :
    KB.CptCoef (T.bs 0)
      (D.castF hc (D.sliceAt k r T.base.z T.base.z' (D.uwG k r T.base.z T.base.z' F 0 hi w a) p)) := by sorry
