-- Prove2me | Theorems.hex_45.hex_f8.Thm_GlobalTheory_TwV_sizeLaw_of_tie
-- name    : GlobalTheory.TwV.sizeLaw_of_tie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:42:35.166777+00:00
-- url     : https://prove2.me/theorems/45f81e8c-5b5a-5889-a09c-f4025caf6cb3
-- title:
--   Tw V: size Law of tie
-- statement:
--   The Tw V construction uses the size Law of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumInvarianceSupportKernelChain.lean#L179-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumInvarianceSupportKernelChain.lean#L179-L180

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwChainWtSharpDivDe
import Definitions.hex_87.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastColumnStepDatumEqTwistTopDatum
import Definitions.hex_96.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFramesStatement
import Definitions.hex_e5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorSameCouplingCosetAllBadPrimesStatement
import Definitions.hex_02.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseCosetRepresentativeBoundedAtBadPrimesStatement
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV

theorem GlobalTheory.TwV.sizeLaw_of_tie : GlobalTheory.TwV.UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => GlobalTheory.TwV.PtEx A a → GlobalTheory.TwV.SizeLaw A a) := by sorry
