-- Prove2me | Theorems.hex_00.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_measurable_invUnits_e15331f8f19b
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_measurable_invUnits_e15331f8f19b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:16:24.892136+00:00
-- url     : https://prove2.me/theorems/00e39d01-8834-5d73-8d5e-f4f25f84b84a
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar measurable inv Units e15331f8f19b: P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar measurable inv Units e15331f8f1
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar measurable inv Units e15331f8f19b construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar measurable inv Units e15331f8f19b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineStabHaar.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineStabHaar.lean#L30-L41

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
omit [NumberField E] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_measurable_invUnits_e15331f8f19b : Measurable (_root_.GroundTheory.Heights₂.Heights.FiniteCovolume.LineStabHaar.invUnits (E := E)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«LineStabHaar».«measurable_invUnits» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_measurable_invUnits_e15331f8f19b
