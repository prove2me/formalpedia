-- Prove2me | Theorems.hex_24.hex_0a.Thm_GlobalTheory_CompanionTheory_CtS_TjChar_ordL_eq_of_v
-- name    : GlobalTheory.CompanionTheory.CtS.TjChar.ordL_eq_of_v
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:28:24.203762+00:00
-- url     : https://prove2.me/theorems/240a9e36-ddfd-5b35-b0db-9e0a56331ed1
-- title:
--   Tj Char: ord L eq of v
-- statement:
--   The Tj Char construction uses the ord L eq of v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeIndicatorFormula.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeIndicatorFormula.lean#L56-L66

import Mathlib
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_a8.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeIndicatorFormula
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_WeylGL_intM_doset
import Theorems.hex_51.hex_d6.Thm_GlobalTheory_WeylGL_intM_tor
import Theorems.hex_e5.hex_7d.Thm_GlobalTheory_WeylGL_tor_add
import Theorems.hex_e7.hex_be.Thm_GlobalTheory_WeylGL_tor_const_comm
import Theorems.hex_2d.hex_8e.Thm_GlobalTheory_WeylGL_tor_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS GlobalTheory.CompanionTheory.CtS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtS GlobalTheory.CompanionTheory.CtS.TjChar
open GlobalTheory.WeylGL (tor tor_val tor_add tor_const_comm IntM intM_tor intM_doset)
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ} {ϖ : w.adicCompletion E}

theorem GlobalTheory.CompanionTheory.CtS.TjChar.ordL_eq_of_v {x : w.adicCompletion E} {m : ℤ} (h : Valued.v x = WithZero.exp (-m)) : ordL x = m := by sorry
