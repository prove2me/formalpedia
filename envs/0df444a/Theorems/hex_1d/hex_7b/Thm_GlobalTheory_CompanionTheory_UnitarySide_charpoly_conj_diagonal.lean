-- Prove2me | Theorems.hex_1d.hex_7b.Thm_GlobalTheory_CompanionTheory_UnitarySide_charpoly_conj_diagonal
-- name    : GlobalTheory.CompanionTheory.UnitarySide.charpoly_conj_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:48.761203+00:00
-- url     : https://prove2.me/theorems/1d7b4556-6d5d-53e3-a045-3b18d13490fa
-- title:
--   Unitary Side: charpoly conj diagonal
-- statement:
--   The Unitary Side construction uses the charpoly conj diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyConjDiagonal.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyConjDiagonal.lean#L13-L18

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_d0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetTwistedConjugacy
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_9a.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyConjDiagonal
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitarySide

theorem GlobalTheory.CompanionTheory.UnitarySide.charpoly_conj_diagonal {K : Type} [Field K] {n : ℕ} (c D g : GL (Fin n) K) (d : Fin n → K)
    (hD : D.val = Matrix.diagonal d) (hg : g = c * D * c⁻¹) :
    g.val.charpoly = ∏ i, (X - C (d i)) := by sorry
