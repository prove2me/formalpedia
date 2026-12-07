-- Prove2me | Theorems.hex_0f.hex_90.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_exp_sub_one_pattern_01030ff16727
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_exp_sub_one_pattern_01030ff16727
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:18.015481+00:00
-- url     : https://prove2.me/theorems/0f90af3b-d207-5fbf-b4bc-f6fc70cdacf5
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One exp sub one pattern 01030ff16727: P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One exp sub one pattern 01030ff16727
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One exp sub one pattern 01030ff16727 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One exp sub one pattern 01030ff16727 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdaptedBasisConjugateZeroEntries.lean#L18-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdaptedBasisConjugateZeroEntries.lean#L18-L43

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_a6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemUnipOfArchFrame
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_ee.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UnipOne

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_exp_sub_one_pattern_01030ff16727 {n : ℕ} (Q : Fin n → Fin n → Prop) (hQt : ∀ i l j, Q i l → Q l j → Q i j)
    (hQlt : ∀ i l, Q i l → i < l) (B : Matrix (Fin n) (Fin n) ℂ) (hB : ∀ a b, B a b ≠ 0 → Q a b) :
    ∀ a b, (NormedSpace.exp B - 1) a b ≠ 0 → Q a b := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UnipOne».«exp_sub_one_pattern» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_exp_sub_one_pattern_01030ff16727
