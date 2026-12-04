-- Prove2me | Theorems.hex_30.hex_23.Thm_GlobalTheory_CompanionTheory_LeviConj_exists_poly_proj
-- name    : GlobalTheory.CompanionTheory.LeviConj.exists_poly_proj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:28:49.481842+00:00
-- url     : https://prove2.me/theorems/30239603-45fe-5af8-80c6-a0c09226b74f
-- title:
--   Levi Conj: exists poly proj
-- statement:
--   The Levi Conj construction uses the exists poly proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L17-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L17-L51

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_06.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyOfIrreduci
import Definitions.hex_7f.hex_2c.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_RestrictRoots
import Definitions.hex_c4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizer
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {E : Type} [Field E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.LeviConj.exists_poly_proj {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : Module.End E V) (hf : (LinearMap.charpoly f).Separable)
    (W : Submodule E V) (hW : ∀ x ∈ W, f x ∈ W) :
    ∃ p : E[X], (∀ x, aeval f p x ∈ W) ∧ ∀ x ∈ W, aeval f p x = x := by sorry
