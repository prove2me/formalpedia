-- Prove2me | Theorems.hex_09.hex_c2.Thm_GlobalTheory_CompanionTheory_EulerV_continuous_pn
-- name    : GlobalTheory.CompanionTheory.EulerV.continuous_pn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:15:02.38645+00:00
-- url     : https://prove2.me/theorems/09c2fde3-a4ac-5768-9a0b-d0e0c3a1ca19
-- title:
--   Euler V: continuous pn
-- statement:
--   The Euler V construction uses the continuous pn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteRestrictionVanishing.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteRestrictionVanishing.lean#L58-L59

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKGLIffVal
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerV
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.EulerV.continuous_pn (v : PlF E) : Continuous (pn n v) := by sorry
