-- Prove2me | Theorems.hex_33.hex_e8.Thm_GlobalTheory_T_omega_trivial_of_p_unit
-- name    : GlobalTheory.T.omega_trivial_of_p_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T21:44:34.469334+00:00
-- url     : https://prove2.me/theorems/33e8c0ae-fb08-5590-87be-cce0e9851c5f
-- title:
--   T: omega trivial of p unit
-- statement:
--   The T construction uses the omega trivial of p unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaTrivialOfPUnitStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaTrivialOfPUnitStatement.lean#L20-L21

import Mathlib
import Definitions.hex_bc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaTrivialOfPUnit
import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_cc.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaTrivialOfPUnitStatement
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.omega_trivial_of_p_unit : ∀ {O : Type} [CommRing O] {p : ℕ} [Fact p.Prime] {A : Over (Sp O)} [GrpObj A] {G : PDivGroup p O} (θ : TorsionMap A G), IsUnit (p : O) → Subsingleton G.omega ∧ θ.IsOmega 0 := by sorry
