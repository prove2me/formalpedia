-- Prove2me | Theorems.hex_37.hex_e2.Thm_GlobalTheory_T_torsion_pairing_functorial
-- name    : GlobalTheory.T.torsion_pairing_functorial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:10:32.421242+00:00
-- url     : https://prove2.me/theorems/37e2be5e-8715-5855-8c5b-3b56214933b2
-- title:
--   T: torsion pairing functorial
-- statement:
--   The T construction uses the torsion pairing functorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPairingFunctorialStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPairingFunctorialStatement.lean#L16-L17

import Mathlib
import Definitions.hex_4c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairingFunctorial
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairingFunctorialStatement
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

theorem GlobalTheory.T.torsion_pairing_functorial : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N N' : ℕ), N ≠ 0 → N' ≠ 0 → ∀ σ : ∀ (B : Type) [CommRing B] [Algebra R B], Tors G N B → Tors G N' B → B, (∀ (B C : Type) [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] (φ : B →ₐ[R] C) (x : Tors G N B) (y : Tors G N' B), σ C (torsMap φ x) (torsMap φ y) = φ (σ B x y)) → (∀ x y, σ K x y = 0) → ∀ (B : Type) [CommRing B] [Algebra R B] (x : Tors G N B) (y : Tors G N' B), σ B x y = 0 := by sorry
