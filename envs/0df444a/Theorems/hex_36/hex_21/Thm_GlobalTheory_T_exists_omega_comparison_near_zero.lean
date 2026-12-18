-- Prove2me | Theorems.hex_36.hex_21.Thm_GlobalTheory_T_exists_omega_comparison_near_zero
-- name    : GlobalTheory.T.exists_omega_comparison_near_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:27:53.35708+00:00
-- url     : https://prove2.me/theorems/3621f4f5-07d9-545d-beca-45aca12a724f
-- title:
--   T: exists omega comparison near zero
-- statement:
--   The T construction uses the exists omega comparison near zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOmegaComparisonNearZeroStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOmegaComparisonNearZeroStatement.lean#L16-L17

import Mathlib
import Definitions.hex_05.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOmegaComparisonNearZero
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_50.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOmegaComparisonNearZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_omega_comparison_near_zero : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [CharZero R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (GG : PDivGroup p R) (θ : TorsionMap G GG), θ.IsOpenNearZero → ∃ c : Pdiv.omega G →ₗ[R] GG.omega, θ.IsOmega c := by sorry
