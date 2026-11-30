-- Prove2me | Theorems.hex_1b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicLatticeDictionary_proof_402567d28bfb
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicLatticeDictionary_proof_402567d28bfb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:37:29.001793+00:00
-- url     : https://prove2.me/theorems/1b317c26-6e64-5539-b1e9-5038b06895b9
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Adelic Lattice Dictionary proof 402567d28bfb: P2 M Ground Theory Heights  Heights Finite Covolume Adelic Lattice Dictionary proof 402567d28bfb
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Adelic Lattice Dictionary proof 402567d28bfb construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Adelic Lattice Dictionary proof 402567d28bfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L194-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L194-L206

import Mathlib
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
import Definitions.hex_5c.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicLatticeDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [IsTotallyReal F] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicLatticeDictionary_proof_402567d28bfb (h : HermitianForm F E W) (v : Basis ι E W) :
    AdelicLatticeDictionary.Statement h v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«AdelicLatticeDictionary».«proof» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicLatticeDictionary_proof_402567d28bfb
