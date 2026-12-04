-- Prove2me | Theorems.hex_2d.hex_8d.Thm_GlobalTheory_GaloisPoints_exists_factor_of_fixed
-- name    : GlobalTheory.GaloisPoints.exists_factor_of_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:51.087882+00:00
-- url     : https://prove2.me/theorems/2d8d0275-2302-5a56-8810-ba182b8c8fc3
-- title:
--   Galois Points: exists factor of fixed
-- statement:
--   The Galois Points construction uses the exists factor of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomOfEquivariant.lean#L12-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomOfEquivariant.lean#L12-L37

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

theorem GlobalTheory.GaloisPoints.exists_factor_of_fixed {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    (em : L →ₐ[K] AlgebraicClosure K) {Y : Scheme} (y : Sp (AlgebraicClosure K) ⟶ Y)
    (h : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, (∀ a, σ (em a) = em a) →
      spMap σ.toAlgHom.toRingHom ≫ y = y) :
    ∃ z : Sp L ⟶ Y, spMap em.toRingHom ≫ z = y := by sorry
