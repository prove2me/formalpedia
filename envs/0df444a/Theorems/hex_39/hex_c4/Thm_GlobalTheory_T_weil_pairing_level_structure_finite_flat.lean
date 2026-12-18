-- Prove2me | Theorems.hex_39.hex_c4.Thm_GlobalTheory_T_weil_pairing_level_structure_finite_flat
-- name    : GlobalTheory.T.weil_pairing_level_structure_finite_flat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:48:39.528221+00:00
-- url     : https://prove2.me/theorems/39c442ee-9a51-54a8-b507-e5fa7c07628e
-- title:
--   T: weil pairing level structure finite flat
-- statement:
--   The T construction uses the weil pairing level structure finite flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingLevelStructureFiniteFlatStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingLevelStructureFiniteFlatStatement.lean#L16-L17

import Mathlib
import Definitions.hex_1d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingLevelStructureFiniteFlat
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_58.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingLevelStructureFiniteFlatStatement
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_c0.hex_b0.Thm_GlobalTheory_GroupBplus_GroupSt_all
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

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

theorem GlobalTheory.T.weil_pairing_level_structure_finite_flat : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (A : Type) [CommRing A] [HopfAlgebra R A] [IsCocomm R A] [Module.Finite R A] [Module.Projective R A] (θ : TorsPt G N A), IsLevel K θ → ∀ e : (A →ₐ[R] K) → (A →ₐ[R] K) → K, (∀ x y z w : A →ₐ[R] K, toConv z = toConv x * toConv y → e z w = e x w * e y w ∧ e w z = e w x * e w y) → (∀ x y, e x y ≠ 0) → (∀ (B : Type) [CommRing B] [Algebra R B] (z z' : Tors G N B), ∃ c : B, ∀ ψ : B →ₐ[R] K, ψ c = e (θ.pt K (torsMap ψ z)) (θ.pt K (torsMap ψ z'))) → ∃ T : A ⊗[R] A, ∀ x y : A →ₐ[R] K, Algebra.TensorProduct.lift x y (fun _ _ => .all _ _) T = e x y := by sorry
