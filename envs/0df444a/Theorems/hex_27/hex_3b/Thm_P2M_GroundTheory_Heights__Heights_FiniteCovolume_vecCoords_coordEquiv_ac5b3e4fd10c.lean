-- Prove2me | Theorems.hex_27.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_vecCoords_coordEquiv_ac5b3e4fd10c
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_vecCoords_coordEquiv_ac5b3e4fd10c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:33:45.717714+00:00
-- url     : https://prove2.me/theorems/273b423b-b1ca-534c-9570-e22b748dedd9
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume vec Coords coord Equiv ac5b3e4fd10c: P2 M Ground Theory Heights  Heights Finite Covolume vec Coords coord Equiv ac5b3e4fd10c
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume vec Coords coord Equiv ac5b3e4fd10c construction uses the P2 M Ground Theory Heights  Heights Finite Covolume vec Coords coord Equiv ac5b3e4fd10c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L69-L71

import Mathlib
import Definitions.hex_92.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicLattices
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_vecCoords_coordEquiv_ac5b3e4fd10c {κ : Type*} [Fintype κ] (b : Basis κ F E) (v : Basis ι E W) (x : W)
    (i : ι) (k : κ) : vecCoords F b (coordEquiv F v x) (i, k) = b.repr (v.repr x i) k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«vecCoords_coordEquiv» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_vecCoords_coordEquiv_ac5b3e4fd10c
