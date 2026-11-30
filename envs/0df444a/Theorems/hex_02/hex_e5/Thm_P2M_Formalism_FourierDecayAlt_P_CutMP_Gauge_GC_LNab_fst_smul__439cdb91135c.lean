-- Prove2me | Theorems.hex_02.hex_e5.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_smul__439cdb91135c
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_smul__439cdb91135c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:40:37.351555+00:00
-- url     : https://prove2.me/theorems/02e56a42-17ab-5284-8cf0-6cd4f95f34ce
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst smul  439cdb91135c: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst smul  439cdb91135c
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst smul  439cdb91135c construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst smul  439cdb91135c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalNablaHolds.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalNablaHolds.lean#L135-L138

import Definitions.hex_2a.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
import Definitions.hex_67.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalNablaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_smul__439cdb91135c (c : ℂ) (a : Q.Pr V) : (c • a).1 = c • a.1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«LNab».«fst_smul'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_smul__439cdb91135c
