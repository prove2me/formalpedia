-- Prove2me | Theorems.hex_00.hex_6f.Thm_GlobalTheory_T_consecutiveClassesKernel_eq_kernelFunction_transported
-- name    : GlobalTheory.T.consecutiveClassesKernel_eq_kernelFunction_transported
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:48:14.335007+00:00
-- url     : https://prove2.me/theorems/006f274f-1ca7-50e6-a15e-a8f7ceb49318
-- title:
--   T: consecutive Classes Kernel eq kernel Function transported
-- statement:
--   The T construction uses the consecutive Classes Kernel eq kernel Function transported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConsecutiveClassesKernelEqKernelFunctionTransporStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConsecutiveClassesKernelEqKernelFunctionTransporStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConsecutiveClassesKernelEqKernelFunctionTranspor
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_a0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConsecutiveClassesKernelEqKernelFunctionTransporStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.consecutiveClassesKernel_eq_kernelFunction_transported : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ Xi muT, AdLawAt A dtU a Xi muT → ∀ i (hi : i + 1 ≤ D.R.m) c c', (t.rd u μ).Th t.seam t.amb i c c' = kerTh t.B t.χ (ssRec t u μ) (t.rd u μ).lev (t.seam.lat ((t.rd u μ).N i c)) (t.seam.lat ((t.rd u μ).N (i + 1) c')) (fun x => (t.rd u μ).Xi i c c' (seamHom t.seam x))) := by sorry
