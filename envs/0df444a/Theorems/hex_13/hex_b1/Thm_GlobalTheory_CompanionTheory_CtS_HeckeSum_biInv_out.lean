-- Prove2me | Theorems.hex_13.hex_b1.Thm_GlobalTheory_CompanionTheory_CtS_HeckeSum_biInv_out
-- name    : GlobalTheory.CompanionTheory.CtS.HeckeSum.biInv_out
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:26:21.174297+00:00
-- url     : https://prove2.me/theorems/13b157bf-92ea-5ed4-af98-af31cba2b107
-- title:
--   Hecke Sum: bi Inv out
-- statement:
--   The Hecke Sum construction uses the bi Inv out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeVectorLinearCombination.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeVectorLinearCombination.lean#L34-L39

import Mathlib
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeVectorLinearCombination
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtS GlobalTheory.CompanionTheory.CtS.HeckeSum
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.CtS.HeckeSum.biInv_out {K : Subgroup G} {h : G → ℂ} (hh : IsBiInv K h) (g : G) :
    h ((g : G ⧸ K).out) = h g := by sorry
