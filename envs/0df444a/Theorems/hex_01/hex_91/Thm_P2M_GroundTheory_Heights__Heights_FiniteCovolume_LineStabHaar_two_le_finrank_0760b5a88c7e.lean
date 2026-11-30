-- Prove2me | Theorems.hex_01.hex_91.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_two_le_finrank_0760b5a88c7e
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_two_le_finrank_0760b5a88c7e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:16:16.767788+00:00
-- url     : https://prove2.me/theorems/019199ef-5ee0-5d03-8150-40ff23db39a1
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar two le finrank 0760b5a88c7e: P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar two le finrank 0760b5a88c7e
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar two le finrank 0760b5a88c7e construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar two le finrank 0760b5a88c7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineStabHaar.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineStabHaar.lean#L45-L56

import Mathlib
import Definitions.hex_da.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsLineStabHaar
import Definitions.hex_72.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsSemidirectHaar
import Definitions.hex_00.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsUnitsInvHaar
import Definitions.hex_47.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsTorusEmbedding
import Definitions.hex_5a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsLineEigenvalue
import Definitions.hex_c2.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsTorusModulus
import Definitions.hex_6d.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineStabHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [NumberField F] [NumberField E] [IsTotallyReal F] [IsTotallyComplex E] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_two_le_finrank_0760b5a88c7e {h : HermitianForm F E W} (v : Basis ι E W) {x₀ w₀ : W}
    (hx₀ : x₀ ≠ 0) (hp : IsHyperbolicPair h x₀ w₀) : 2 ≤ finrank E W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«LineStabHaar».«two_le_finrank» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_two_le_finrank_0760b5a88c7e
