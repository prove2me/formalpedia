-- Prove2me | Theorems.hex_3f.hex_70.Thm_PositivityTheory_Rg_BcB_F_FBL_LpowMulPf_conv_assoc
-- name    : PositivityTheory.Rg.BcB.F.FBL.LpowMulPf.conv_assoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:48:43.671228+00:00
-- url     : https://prove2.me/theorems/3f70a0ff-33d1-5739-b70a-4b7f40cbbd45
-- title:
--   Lpow Mul Pf: conv assoc
-- statement:
--   The Lpow Mul Pf construction uses the conv assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/LpowMulPf.lean#L57-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/LpowMulPf.lean#L57-L120

import Definitions.hex_74.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_NontrivInf
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Definitions.hex_75.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelExistsBis
import Definitions.hex_c9.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_LpowMulPf
import Theorems.hex_b8.hex_85.Thm_Formalism_UG_P_conv_assoc
import Theorems.hex_d5.hex_2d.Thm_GlobalTheory_BadShare_Basic_conv_assoc
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_Orb_conv_assoc
import Theorems.hex_44.hex_7d.Thm_PositivityTheory_Rg_BcB_F_FinConv_cv_hecke

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.BCT PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FBL
open PositivityTheory.Rg.BcB.F.FBL.LpowMulPf
open PositivityTheory.Rg.BcB.F.FinConv (cv cv_hecke)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (K K' : Subgroup H)
variable {K K'}

theorem PositivityTheory.Rg.BcB.F.FBL.LpowMulPf.conv_assoc (hKK : K' ≤ K) (hN : K'.relIndex K ≠ 0) (hO : IsOpen (K' : Set H)) (f₁ f₂ f₃ : H → ℂ)
    (h₁ : IsHecke K' f₁) (h₂ : IsHecke K' f₂) (h₃ : IsHecke K' f₃) :
    cv K (cv K f₁ f₂) f₃ = cv K f₁ (cv K f₂ f₃) := by sorry
