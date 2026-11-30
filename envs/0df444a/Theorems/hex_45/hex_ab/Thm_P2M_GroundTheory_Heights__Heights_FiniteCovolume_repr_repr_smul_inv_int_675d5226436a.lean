-- Prove2me | Theorems.hex_45.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_repr_repr_smul_inv_int_675d5226436a
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_repr_repr_smul_inv_int_675d5226436a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:55.265773+00:00
-- url     : https://prove2.me/theorems/45ab5f8e-26e6-56fc-bb58-e74f7f908afd
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume repr repr smul inv int 675d5226436a: P2 M Ground Theory Heights  Heights Finite Covolume repr repr smul inv int 675d5226436a
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume repr repr smul inv int 675d5226436a construction uses the P2 M Ground Theory Heights  Heights Finite Covolume repr repr smul inv int 675d5226436a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L58-L62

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
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ F E) (h : HermitianForm F E W)
  (v : Basis ι E W)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_repr_repr_smul_inv_int_675d5226436a (d : ℤ) (x : W) (i : ι) (k : κ) :
    b.repr (v.repr ((d : E)⁻¹ • x) i) k = (d : F)⁻¹ * b.repr (v.repr x i) k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«repr_repr_smul_inv_int» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_repr_repr_smul_inv_int_675d5226436a
