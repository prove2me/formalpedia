-- Prove2me | Theorems.hex_02.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_fs_rho_eq_d99a804b71c9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_fs_rho_eq_d99a804b71c9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:02:31.874839+00:00
-- url     : https://prove2.me/theorems/02825df2-5b7f-5d2b-91fb-b7f34dc81e10
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Projection Bounds fs rho eq d99a804b71c9: P2 M Ground Theory Heights  Heights Hilbert Samuel Projection Bounds fs rho eq d99a804b71c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Projection Bounds fs rho eq d99a804b71c9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Projection Bounds fs rho eq d99a804b71c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjectionBounds.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjectionBounds.lean#L37-L38

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_0d.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiBounds
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_fs_rho_eq_d99a804b71c9 (t : Fin (D + 1) → ℂ) : (fsMetric (Fin (D + 1))).ρ t = Real.sqrt (sqN t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjectionBounds».«fs_rho_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_fs_rho_eq_d99a804b71c9
