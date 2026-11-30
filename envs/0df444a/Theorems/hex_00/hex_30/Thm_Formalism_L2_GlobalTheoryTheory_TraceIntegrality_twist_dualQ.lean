-- Prove2me | Theorems.hex_00.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_dualQ
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.twist_dualQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:29:16.670326+00:00
-- url     : https://prove2.me/theorems/0030d410-41d1-57df-91ba-3726fdd4d99f
-- title:
--   Trace Integrality: twist dual Q
-- statement:
--   The Trace Integrality construction uses the twist dual Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingIntegralNormalised.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingIntegralNormalised.lean#L18-L22

import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.twist_dualQ {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg) (v : MvPolynomial (Fin n × Fin n) ℚ) (hv : v ∈ dualWeyl ℚ n n sg.natW) :
    dpowR ℚ n sg.detShift.toNat * v ∈ weyl ℚ n n le_rfl (sgNat sg) := by sorry
