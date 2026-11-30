-- Prove2me | Theorems.hex_02.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_reflB_sq
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt.reflB_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:40:56.345809+00:00
-- url     : https://prove2.me/theorems/023b524c-701e-5453-b25c-c37c15452b94
-- title:
--   KPt: refl B sq
-- statement:
--   The KPt construction uses the refl B sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGenTransferKPt.lean#L134-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGenTransferKPt.lean#L134-L147

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {m : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt.reflB_sq {Bs : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hon : ∀ a b, herm (Hpk k r) (Bs a) (Bs b) = if a = b then 1 else 0) :
    reflB (k := k) (r := r) Bs * reflB Bs = 1 := by sorry
