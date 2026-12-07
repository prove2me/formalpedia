-- Prove2me | Theorems.hex_1c.hex_ae.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypWitt_witt_e0
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypWitt.witt_e0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:20:13.186605+00:00
-- url     : https://prove2.me/theorems/1cae6bb5-7550-5831-81ef-dc1743918453
-- title:
--   Hyp Witt: witt e0
-- statement:
--   The Hyp Witt construction uses the witt e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalWittIsotropicToE0.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalWittIsotropicToE0.lean#L26-L29

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_18.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicFreeVectorsSameGram
import Definitions.hex_47.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittIsotropicToE0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypWitt

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypWitt.witt_e0 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R], IsLocR R → ∀ x : Fin 1 → Fin (M + 2) → R ⊗[F] E, LinearIndependent (R ⊗[F] E) x → gramR R σ (hypOne J) x = 0 → ∃ g : HA R σ (hypOne J), actW R σ (hypOne J) g (e0 _ M) = x := by sorry
