-- Prove2me | Theorems.hex_37.hex_0d.Thm_GlobalTheory_GaloisPoints_exists_hom_of_equivariant
-- name    : GlobalTheory.GaloisPoints.exists_hom_of_equivariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:51.141292+00:00
-- url     : https://prove2.me/theorems/370ddb99-f947-5c1a-bea2-a061d6548b94
-- title:
--   Galois Points: exists hom of equivariant
-- statement:
--   The Galois Points construction uses the exists hom of equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomOfEquivariant.lean#L61-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomOfEquivariant.lean#L61-L141

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_95.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomOfEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.GaloisPoints

theorem GlobalTheory.GaloisPoints.exists_hom_of_equivariant : ∀ (K : Type) [Field K] [CharZero K] (X Y : Over (Sp K)), IsFinite X.hom → Etale X.hom → ∀ f : (Over.mk (spMap (algebraMap K (AlgebraicClosure K))) ⟶ X) → (Over.mk (spMap (algebraMap K (AlgebraicClosure K))) ⟶ Y), (∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) x x', x'.left = spMap σ.toAlgHom.toRingHom ≫ x.left → (f x').left = spMap σ.toAlgHom.toRingHom ≫ (f x).left) → ∃ u : X ⟶ Y, ∀ x, x ≫ u = f x := by sorry
