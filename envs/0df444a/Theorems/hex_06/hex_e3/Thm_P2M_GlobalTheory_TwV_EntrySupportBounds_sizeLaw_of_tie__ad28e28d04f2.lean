-- Prove2me | Theorems.hex_06.hex_e3.Thm_P2M_GlobalTheory_TwV_EntrySupportBounds_sizeLaw_of_tie__ad28e28d04f2
-- name    : P2M_GlobalTheory_TwV_EntrySupportBounds_sizeLaw_of_tie__ad28e28d04f2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:48:06.98048+00:00
-- url     : https://prove2.me/theorems/06e37c32-282b-5d20-bdc9-507b7a5646a9
-- title:
--   P2 M Global Theory Tw V Entry Support Bounds size Law of tie  ad28e28d04f2: P2 M Global Theory Tw V Entry Support Bounds size Law of tie  ad28e28d04f2
-- statement:
--   The P2 M Global Theory Tw V Entry Support Bounds size Law of tie  ad28e28d04f2 construction uses the P2 M Global Theory Tw V Entry Support Bounds size Law of tie  ad28e28d04f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumInvarianceSupportKernelChain.lean#L138-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumInvarianceSupportKernelChain.lean#L138-L175

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwChainWtSharpDivDe
import Definitions.hex_87.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastColumnStepDatumEqTwistTopDatum
import Definitions.hex_96.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFramesStatement
import Definitions.hex_e5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorSameCouplingCosetAllBadPrimesStatement
import Definitions.hex_02.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseCosetRepresentativeBoundedAtBadPrimesStatement
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChain
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.EntrySupportBounds
open GlobalTheory.Mem.Col2 GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 800000

theorem P2M_GlobalTheory_TwV_EntrySupportBounds_sizeLaw_of_tie__ad28e28d04f2 : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → SizeLaw A a) := by sorry

alias «GlobalTheory».«TwV».«EntrySupportBounds».«sizeLaw_of_tie'» := P2M_GlobalTheory_TwV_EntrySupportBounds_sizeLaw_of_tie__ad28e28d04f2
