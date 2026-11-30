-- Prove2me | Theorems.hex_1b.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_sliceLoc_add
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.sliceLoc_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:43:28.814371+00:00
-- url     : https://prove2.me/theorems/1b1fcb75-7121-5110-b193-b57abeddf5ea
-- title:
--   GC: slice Loc add
-- statement:
--   The GC construction uses the slice Loc add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSLSliceSS.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSLSliceSS.lean#L20-L24

import Definitions.hex_4f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLocalCut
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_da.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLSliceSS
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
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.sliceLoc_add {T S : Module.End ℂ (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')} (hT : SliceLoc P Bs T)
    (hS : SliceLoc P Bs S) : SliceLoc P Bs (T + S) := by sorry
