-- Prove2me | Theorems.hex_3d.hex_8b.Thm_GlobalTheory_T_finiteAdelicDatum_rationalInvariance_of_kernelChain
-- name    : GlobalTheory.T.finiteAdelicDatum_rationalInvariance_of_kernelChain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:46:57.456664+00:00
-- url     : https://prove2.me/theorems/3d8b5ee3-cb04-5201-9d15-8ab27369a1b4
-- title:
--   T: finite Adelic Datum rational Invariance of kernel Chain
-- statement:
--   The T construction uses the finite Adelic Datum rational Invariance of kernel Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicDatumRationalInvarianceOfKernelChainStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicDatumRationalInvarianceOfKernelChainStatement.lean#L6-L7

import Mathlib
import Definitions.hex_05.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChain
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteAdelicDatum_rationalInvariance_of_kernelChain : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → (∀ i hi, PtAway A a i hi) → RatLaw A a) := by sorry
