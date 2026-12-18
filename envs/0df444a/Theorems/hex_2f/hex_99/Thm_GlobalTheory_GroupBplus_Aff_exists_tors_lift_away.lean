-- Prove2me | Theorems.hex_2f.hex_99.Thm_GlobalTheory_GroupBplus_Aff_exists_tors_lift_away
-- name    : GlobalTheory.GroupBplus.Aff.exists_tors_lift_away
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:09:07.471486+00:00
-- url     : https://prove2.me/theorems/2f99c45b-8796-55f4-a5ba-3b329bc1cc08
-- title:
--   Aff: exists tors lift away
-- statement:
--   The Aff construction uses the exists tors lift away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointSpreadsOut.lean#L48-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointSpreadsOut.lean#L48-L83

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechartStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_52.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointSection
import Definitions.hex_87.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSpreadsOut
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
open GlobalTheory.GroupBplus.Aff.TorsLift

theorem GlobalTheory.GroupBplus.Aff.exists_tors_lift_away : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (k : Type) [Field k] [Algebra R k] (z : Tors G N k), ∃ (r : R) (ψ : Localization.Away r →ₐ[R] k) (z' : Tors G N (Localization.Away r)), torsMap ψ z' = z := by sorry
