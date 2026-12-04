-- Prove2me | Theorems.hex_1d.hex_94.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypUnit_exists_unitary
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.exists_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:19:45.35993+00:00
-- url     : https://prove2.me/theorems/1d940f08-a1f6-55cf-87cf-284ed24f4f44
-- title:
--   Hyp Unit: exists unitary
-- statement:
--   The Hyp Unit construction uses the exists unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMovingUnitVector.lean#L147-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMovingUnitVector.lean#L147-L169

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_75.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMovingUnitVector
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypUnit
variable {K : Type} [CommRing K] {M : ℕ}
variable (s : K →+* K) (A : Matrix (Fin M) (Fin M) K)

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.exists_unitary (hs : ∀ e, s (s e) = e) (hA : ∀ i j, s (A j i) = A i j) (c : K)
    (x : Fin (M + 2) → K) (hx : IsUnit (x 0)) (hc : c + s c = hform s (hypOne A) x x) :
    ∃ g : GL (Fin (M + 2)) K, g ∈ Formalism.UG.UJ s (hypOne A) ∧
      ∀ v, (g : Matrix (Fin (M + 2)) (Fin (M + 2)) K).mulVec v = cvK s A c x v := by sorry
