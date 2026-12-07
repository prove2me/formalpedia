-- Prove2me | Theorems.hex_2d.hex_af.Thm_P2M_GlobalTheory_CompanionTheory_TwistOrbit_proper__b62b9bb5c283
-- name    : P2M_GlobalTheory_CompanionTheory_TwistOrbit_proper__b62b9bb5c283
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:31.699278+00:00
-- url     : https://prove2.me/theorems/2daf7b9b-d082-5266-97b0-a1ec16178384
-- title:
--   P2 M Global Theory Companion Theory Twist Orbit proper  b62b9bb5c283: P2 M Global Theory Companion Theory Twist Orbit proper  b62b9bb5c283
-- statement:
--   The P2 M Global Theory Companion Theory Twist Orbit proper  b62b9bb5c283 construction uses the P2 M Global Theory Companion Theory Twist Orbit proper  b62b9bb5c283 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSupportFacts.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSupportFacts.lean#L54-L68

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_3a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitCompactModCentralizerSeparableLocalStatement
import Definitions.hex_b7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCommutingTwistedConjCompactMemTwistedCentral
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistOrbit
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_CompanionTheory_TwistOrbit_proper__b62b9bb5c283 (hU : Unr E) (n : ℕ) (w : Pl E) (y : GLw n w) (hy : (nrmL n w y).val.charpoly.Separable)
    (C : Set (GLw n w)) (hC : IsCompact C) : ∃ D : Set (GLw n w), IsCompact D ∧
      ∀ x : GLw n w, x⁻¹ * y * thL n w x ∈ C → ∃ t ∈ twCent (thL n w) y, ∃ d ∈ D, x = t * d := by sorry

alias «GlobalTheory».«CompanionTheory».«TwistOrbit».«proper'» := P2M_GlobalTheory_CompanionTheory_TwistOrbit_proper__b62b9bb5c283
