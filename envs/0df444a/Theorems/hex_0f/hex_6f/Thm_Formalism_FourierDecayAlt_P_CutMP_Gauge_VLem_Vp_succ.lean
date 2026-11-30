-- Prove2me | Theorems.hex_0f.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_Vp_succ
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.Vp_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:57:19.406559+00:00
-- url     : https://prove2.me/theorems/0f6fd12e-1511-50fb-bb04-a4e29cfb7e3f
-- title:
--   VLem: Vp succ
-- statement:
--   The VLem construction uses the Vp succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeGVTr.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeGVTr.lean#L17-L19

import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.Vp_succ (P : M.Par) (Y : ℂ) (i : ℕ) (h : i < P.r) :
    Vp P Y (i + 1) = Wd.Ts (MA.siteA P (MA.DQ P) ⟨i, h⟩) Y * Vp P Y i := by sorry
