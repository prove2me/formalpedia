-- Prove2me | solution 1 for GlobalTheory.Mum.TensTor.PairVal.comp_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:36:45.597692+00:00
-- url     : https://prove2.me/submissions/cdd2eae3-0f04-409c-bfaf-41d6db80845e

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_45.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorsionPairingEqProdFactorPairings
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensTor GlobalTheory.Mum.TensTor.PairVal
theorem _root_.solution {B C : Type} [CommGroup B] [CommGroup C] {r : ℕ} {φ : B → Fin r → C}
    (h : ∀ x y j, φ (x * y) j = φ x j * φ y j) (x : B) (m : ℕ) (j : Fin r) : φ (x ^ m) j = φ x j ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 := h 1 1 j
    rw [_root_.one_mul] at h1
    simpa using h1
  | succ m ih => rw [pow_succ, h, ih, pow_succ]
