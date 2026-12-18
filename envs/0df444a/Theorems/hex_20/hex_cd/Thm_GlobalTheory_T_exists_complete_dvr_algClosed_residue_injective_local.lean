-- Prove2me | Theorems.hex_20.hex_cd.Thm_GlobalTheory_T_exists_complete_dvr_algClosed_residue_injective_local
-- name    : GlobalTheory.T.exists_complete_dvr_algClosed_residue_injective_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:19:06.729725+00:00
-- url     : https://prove2.me/theorems/20cdcb39-4084-582c-87c2-a8008eaa77f6
-- title:
--   T: exists complete dvr alg Closed residue injective local
-- statement:
--   The T construction uses the exists complete dvr alg Closed residue injective local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrAlgClosedResidueInjectiveLocalStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrAlgClosedResidueInjectiveLocalStatement.lean#L10-L11

import Mathlib
import Definitions.hex_02.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrAlgClosedResidueInjectiveLocal
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_d2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrAlgClosedResidueInjectiveLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_complete_dvr_algClosed_residue_injective_local : ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] [IsNoetherianRing V], ¬ IsField V → Nonempty (ℚ →+* V) → ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (ρ : V →+* W), IsAdicComplete (maximalIdeal W) W ∧ IsAlgClosed (ResidueField W) ∧ Function.Injective ρ ∧ IsLocalHom ρ := by sorry
