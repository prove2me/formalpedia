-- Prove2me | Theorems.hex_41.hex_99.Thm_GlobalTheory_CompanionTheory_LeviConj_gram_cT
-- name    : GlobalTheory.CompanionTheory.LeviConj.gram_cT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:28:22.109338+00:00
-- url     : https://prove2.me/theorems/41999f06-68f6-5742-bba9-8a078f9fe1f6
-- title:
--   Levi Conj: gram c T
-- statement:
--   The Levi Conj construction uses the gram c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L117-L120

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

theorem GlobalTheory.CompanionTheory.LeviConj.gram_cT (hs : ∀ x, s (s x) = x) {J : Matrix (Fin n) (Fin n) E} (hJ : cT s J = J)
    {a b : Type} [Fintype a] [Fintype b] (A : Matrix (Fin n) a E) (B : Matrix (Fin n) b E) :
    cT s (cT s A * J * B) = cT s B * J * A := by sorry
