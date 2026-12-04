-- Prove2me | Theorems.hex_2d.hex_97.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_herm_smul_left__615f717f876f
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_herm_smul_left__615f717f876f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:33.227474+00:00
-- url     : https://prove2.me/theorems/2d971c0a-0c41-5496-a7fd-4252a6f790f5
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC herm smul left  615f717f876f: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC herm smul left  615f717f876f
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC herm smul left  615f717f876f construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC herm smul left  615f717f876f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L239-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L239-L241

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_69.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRSec
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_53.hex_e1.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_left__bcf36eb50b87

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.GTRRSecH

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_herm_smul_left__615f717f876f {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (c : ℂ) (v w : ι → ℂ) :
    herm H (c • v) w = c * herm H v w := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«herm_smul_left'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_herm_smul_left__615f717f876f
