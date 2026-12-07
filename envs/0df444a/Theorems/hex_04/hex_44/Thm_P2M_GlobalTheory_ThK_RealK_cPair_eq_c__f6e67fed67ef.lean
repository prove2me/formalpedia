-- Prove2me | Theorems.hex_04.hex_44.Thm_P2M_GlobalTheory_ThK_RealK_cPair_eq_c__f6e67fed67ef
-- name    : P2M_GlobalTheory_ThK_RealK_cPair_eq_c__f6e67fed67ef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:43.717487+00:00
-- url     : https://prove2.me/theorems/0444b9c0-0815-58c2-a9ce-1f418e4f9f38
-- title:
--   P2 M Global Theory Th K Real K c Pair eq c  f6e67fed67ef: P2 M Global Theory Th K Real K c Pair eq c  f6e67fed67ef
-- statement:
--   The P2 M Global Theory Th K Real K c Pair eq c  f6e67fed67ef construction uses the P2 M Global Theory Th K Real K c Pair eq c  f6e67fed67ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenSubHwOfSurjective.lean#L337-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenSubHwOfSurjective.lean#L337-L341

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RealK
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK.DescB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n R S : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (τ : ∀ w : InfinitePlace F, EmbOver E w) (w : InfinitePlace F)
variable {τ w} {C : Matrix (Fin n) (Ix R S) ℂ} {T : Submodule ℂ (UA σ J → ℂ)}
variable {a a' p q i j : ℕ} (κ : ℤ)

theorem P2M_GlobalTheory_ThK_RealK_cPair_eq_c__f6e67fed67ef (hR : R + (p + q) + (i + j) = a + a') (hS : S + (i + j) = p + q) : cPair R S = c₁ a a' p q := by sorry

alias «GlobalTheory».«ThK».«RealK».«cPair_eq_c₁» := P2M_GlobalTheory_ThK_RealK_cPair_eq_c__f6e67fed67ef
