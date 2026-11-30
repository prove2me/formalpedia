-- Prove2me | Theorems.hex_20.hex_34.Thm_GlobalTheory_CompanionTheory_SplitTwo_glQ_thetaR
-- name    : GlobalTheory.CompanionTheory.SplitTwo.glQ_thetaR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:53:16.223056+00:00
-- url     : https://prove2.me/theorems/20347107-0d55-460b-9f7b-c3c40438f58a
-- title:
--   Split Two: gl Q theta R
-- statement:
--   The Split Two construction uses the gl Q theta R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L86-L91

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable (q : A ≃+* (B × B) × C) (hq : Continuous q) (hq' : Continuous q.symm)

theorem GlobalTheory.CompanionTheory.SplitTwo.glQ_thetaR (σ : A →+* A) (τ : B →+* B) (ρ : C →+* C)
    (h₁ : ∀ x, q₁ q (σ x) = τ (q₁ q x)) (h₂ : ∀ x, q₂ q (σ x) = τ (q₂ q x))
    (h₃ : ∀ x, q₃ q (σ x) = ρ (q₃ q x)) (g : GL (Fin n) A) : glQ q hq hq' (thetaR σ n g) =
      ((thetaR τ n (glQ q hq hq' g).1.1, thetaR τ n (glQ q hq hq' g).1.2), thetaR ρ n (glQ q hq hq' g).2) := by sorry
