-- Prove2me | Theorems.hex_11.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_natCast_le_encard_ptsOver_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.natCast_le_encard_ptsOver_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:15:52.918899+00:00
-- url     : https://prove2.me/theorems/118febc0-6a16-5312-a52d-24558215e22b
-- title:
--   Crofton: nat Cast le encard pts Over iff
-- statement:
--   The Crofton construction uses the nat Cast le encard pts Over iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MeasurableFibreCountOver.lean#L62-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MeasurableFibreCountOver.lean#L62-L105

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_12.hex_73.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open TopologicalSpace
variable {m n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.natCast_le_encard_ptsOver_iff (S : Set (EuclideanSpace ℂ (Fin n))) (π : Fin m → Fin n → ℂ)
    (w : EuclideanSpace ℂ (Fin m)) (N : ℕ) :
    (N : ℕ∞) ≤ (ptsOver S π w).encard ↔
      ∃ f : Fin N → countableBasis (EuclideanSpace ℂ (Fin n)),
        (∀ i j, i ≠ j → Disjoint (f i : Set (EuclideanSpace ℂ (Fin n))) (f j)) ∧
        ∀ i, ∃ y ∈ S ∩ (f i : Set (EuclideanSpace ℂ (Fin n))), linProj π y = w := by sorry
