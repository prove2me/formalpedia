-- Prove2me | Theorems.hex_38.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_trunc_empty_733f55f60f33
-- name    : P2M_GroundTheory_Heights__Heights_StrongApprox_trunc_empty_733f55f60f33
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T13:39:59.982722+00:00
-- url     : https://prove2.me/theorems/380bc8f3-a050-4cd2-bd8b-4efaa1d0a98f
-- title:
--   P2 M Ground Theory Heights  Heights Strong Approx trunc empty 733f55f60f33: P2 M Ground Theory Heights  Heights Strong Approx trunc empty 733f55f60f33
-- statement:
--   The P2 M Ground Theory Heights  Heights Strong Approx trunc empty 733f55f60f33 construction uses the P2 M Ground Theory Heights  Heights Strong Approx trunc empty 733f55f60f33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StrongApproximation/Statements.lean#L380-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StrongApproximation/Statements.lean#L380-L381

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_70.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_LocGen
import Definitions.hex_67.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_DenseRangeFiniteAdele
import Definitions.hex_d7.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_EichAlongSub
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_40.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.StrongApprox
open Matrix NumberField IsDedekindDomain TensorProduct Topology ReciprocityTheory.ChartRestriction.G.SA
open QuadraticAlgebra GroundTheory.Heights₂.Theta GroundTheory.Automorphic
attribute [local instance] topAE
attribute [local instance] isModuleTopology_AE

theorem P2M_GroundTheory_Heights__Heights_StrongApprox_trunc_empty_733f55f60f33 (x : Matrix (Fin 2) (Fin 2) (AE ℚ GaussQ)) : trunc GaussQ ∅ x = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StrongApprox».«trunc_empty» := P2M_GroundTheory_Heights__Heights_StrongApprox_trunc_empty_733f55f60f33
