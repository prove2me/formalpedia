-- Prove2me | Theorems.hex_2f.hex_ab.Thm_GroundTheory_Automorphic_AdelicGLn_TensorDecomposition_nonempty_equiv
-- name    : GroundTheory.Automorphic.AdelicGLn.TensorDecomposition.nonempty_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:55:36.651812+00:00
-- url     : https://prove2.me/theorems/2fabf734-f0b5-5315-9096-0baaaad98b0d
-- title:
--   Tensor Decomposition: nonempty equiv
-- statement:
--   The Tensor Decomposition construction uses the nonempty equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L216-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L216-L229

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open Filter Function Module Set NumberField IsDedekindDomain
open scoped _root_.RestrictedProduct
open GroundTheory.Automorphic.AdelicGLn
open RestrictedTensor
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
attribute [instance] TensorDecomposition.instAddCommGroup TensorDecomposition.instModule
open GroundTheory.Automorphic.AdelicGLn.TensorDecomposition
variable {ρ : Representation ℂ (FiniteAdelicGL K n) V}

theorem GroundTheory.Automorphic.AdelicGLn.TensorDecomposition.nonempty_equiv (D D' : TensorDecomposition K n ρ) (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((D.π v).Equiv (D'.π v)) := by sorry
