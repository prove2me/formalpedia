-- Prove2me | Theorems.hex_0b.hex_4f.Thm_GlobalTheory_CompanionTheory_FmPowP_exists_level
-- name    : GlobalTheory.CompanionTheory.FmPowP.exists_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:36.482681+00:00
-- url     : https://prove2.me/theorems/0b4f19c1-2b44-5ea1-9145-71944da27195
-- title:
--   Fm Pow P: exists level
-- statement:
--   The Fm Pow P construction uses the exists level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactMaximalPairPlace.lean#L142-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactMaximalPairPlace.lean#L142-L153

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA
open scoped Classical
attribute [local instance] borelG borelF borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FmPowP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.FmPowP.exists_level {w : Pl E} {U : Subgroup (GLw a w × GLw b w)} (hU : IsOpen (U : Set (GLw a w × GLw b w)))
    (hUK : U ≤ K2 a b w) :
    ∃ (V₁ : Subgroup (GLw a w)) (V₂ : Subgroup (GLw b w)), IsLevel (thL a w) (GlobalTheory.LFun.KGL w a) V₁ ∧
      IsLevel (thL b w) (GlobalTheory.LFun.KGL w b) V₂ ∧ V₁.prod V₂ ≤ U := by sorry
