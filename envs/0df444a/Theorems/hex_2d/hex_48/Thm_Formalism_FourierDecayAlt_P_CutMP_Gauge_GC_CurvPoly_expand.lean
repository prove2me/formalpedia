-- Prove2me | Theorems.hex_2d.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_expand
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:18.802156+00:00
-- url     : https://prove2.me/theorems/2d48e20c-7d8c-525f-8f61-93c2395c0056
-- title:
--   Curv Poly: expand
-- statement:
--   The Curv Poly construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L87-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L87-L119

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.expand {A : Type} [Ring A] [Algebra ℂ A] (m : ℕ) (GG GGi K α β γ Wt1 Wt2 Θ : A)
    (x w ml X' W' : ℂ → A)
    (hx : ∀ u, x u = u ^ (m + 1) • (1 : A) + u ^ m • K + X' u) (hX' : PLT m X')
    (hw : ∀ u, w u = u ^ (m + 3) • Wt1 + u ^ (m + 2) • Wt2 + W' u) (hW' : PLT (m + 2) W')
    (hml : ∀ u, ml u = u ^ 2 • α + u • β + γ)
    (C1 : GG * α + GGi * Wt1 = 1) (C2 : GG * β + GG * K * α + GGi * Wt2 = Θ) :
    PLT (m + 2) (fun u => GGi * w u + GG * x u * ml u - u ^ (m + 3) • (1 : A) - u ^ (m + 2) • Θ) := by sorry
