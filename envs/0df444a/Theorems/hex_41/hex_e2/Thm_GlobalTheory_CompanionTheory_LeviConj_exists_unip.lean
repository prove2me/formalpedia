-- Prove2me | Theorems.hex_41.hex_e2.Thm_GlobalTheory_CompanionTheory_LeviConj_exists_unip
-- name    : GlobalTheory.CompanionTheory.LeviConj.exists_unip
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:27:40.345032+00:00
-- url     : https://prove2.me/theorems/41e23fd6-d1a9-5a58-9218-ce0cdd74972a
-- title:
--   Levi Conj: exists unip
-- statement:
--   The Levi Conj construction uses the exists unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L141-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L141-L181

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_06.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyOfIrreduci
import Definitions.hex_7f.hex_2c.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_RestrictRoots
import Definitions.hex_c4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviConj
open Polynomial
variable {E : Type} [Field E] (s : E →+* E) {n : ℕ}

theorem GlobalTheory.CompanionTheory.LeviConj.exists_unip {ι : Type} [Fintype ι] [DecidableEq ι] (hs : ∀ x, s (s x) = x)
    (J : Matrix (Fin n) (Fin n) E) (hJ : cT s J = J)
    (P Q Q' : Matrix (Fin n) ι E) (hPP : cT s P * J * P = 0) (hPQ : cT s P * J * Q = 1)
    (hQQ : cT s Q * J * Q = 0) (hPQ' : cT s P * J * Q' = 1) (hQQ' : cT s Q' * J * Q' = 0) :
    ∃ N : Matrix (Fin n) (Fin n) E, cT s N * J * N = J ∧ N * P = P ∧ N * Q = Q' ∧
      ∀ (κ : Type) [Fintype κ] (Z : Matrix (Fin n) κ E), cT s P * J * Z = 0 →
        ∃ K : Matrix ι κ E, N * Z = Z + P * K := by sorry
