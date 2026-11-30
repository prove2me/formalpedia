-- Prove2me | Theorems.hex_18.hex_35.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fns_comm__9c5befd4942a
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fns_comm__9c5befd4942a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:28:41.504131+00:00
-- url     : https://prove2.me/theorems/18351f51-4911-5507-9f50-ed7e4bcd7fe5
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fns comm  9c5befd4942a: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fns comm  9c5befd4942a
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fns comm  9c5befd4942a construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fns comm  9c5befd4942a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/XepolNatDegree.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/XepolNatDegree.lean#L104-L107

import Definitions.hex_dc.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadDZKapLeft
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_2a.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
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
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fns_comm__9c5befd4942a (d : Q.NFData P A) {x y : A}
    (hx : x ∈ ({d.L.ζ, d.L.ζi, d.L.ζb, d.L.ζbi, d.L.GG, d.L.GGi} : Set A))
    (hy : y ∈ ({d.L.ζ, d.L.ζi, d.L.ζb, d.L.ζbi, d.L.GG, d.L.GGi} : Set A)) : x * y = y * x := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«LNab».«fns_comm'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fns_comm__9c5befd4942a
