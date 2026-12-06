-- Prove2me | Theorems.hex_29.hex_0b.Thm_GlobalTheory_CompanionTheory_RatFinG_ratF_mem_UJ
-- name    : GlobalTheory.CompanionTheory.RatFinG.ratF_mem_UJ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:25:15.043603+00:00
-- url     : https://prove2.me/theorems/290b76ab-d28a-5a36-8330-231fc4bebcb4
-- title:
--   Rat Fin G: rat F mem UJ
-- statement:
--   The Rat Fin G construction uses the rat F mem UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalFinitePlaces.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalFinitePlaces.lean#L71-L82

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_1a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGLMassFormula
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_a5.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPositiveHermitianFormStatement
import Definitions.hex_58.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryGroupCompactQuotientStatement
import Definitions.hex_04.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCentralizerUnitaryIffStatement
import Definitions.hex_65.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentRatFCommStatement
import Definitions.hex_83.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionCentralizerStatement
import Definitions.hex_3e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionLatticeCompactStatement
import Definitions.hex_5f.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalFinitePlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatFinG

theorem GlobalTheory.CompanionTheory.RatFinG.ratF_mem_UJ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (H : Matrix (Fin n) (Fin n) E)
    (γ : GL (Fin n) E) : ratF E n γ ∈ UJ (conjFin (IsCMField.complexConj E).toRingEquiv) (H.map (algebraMap E (Af E))) ↔
      γ ∈ UJ (IsCMField.complexConj E).toRingEquiv.toRingHom H := by sorry
