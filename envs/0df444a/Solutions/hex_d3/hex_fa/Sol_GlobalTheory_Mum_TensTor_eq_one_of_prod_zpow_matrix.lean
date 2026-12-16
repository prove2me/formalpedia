-- Prove2me | solution 1 for GlobalTheory.Mum.TensTor.eq_one_of_prod_zpow_matrix
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:33:32.522059+00:00
-- url     : https://prove2.me/submissions/57d96113-2721-4995-a6c9-f1b3f466dc7b

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_9a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorusValueCorrespondenceUniqueComponents
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensTor
theorem _root_.solution {G : Type} [CommGroup G] {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : IsUnit M.det) (f : Fin r → G) (h : ∀ i, ∏ j, f j ^ M i j = 1) (k : Fin r) : f k = 1 := by
  let g : Fin r → Additive G := fun j => Additive.ofMul (f j)
  have hg : ∀ i, ∑ j, M i j • g j = 0 := fun i => by
    simp only [g, ← ofMul_zpow, ← ofMul_prod, h i, ofMul_one]
  have h2 : ∑ j, (M.adjugate * M) k j • g j = 0 := by
    simp only [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_smul, ← Finset.smul_sum, hg, smul_zero, Finset.sum_const_zero]
  rw [Matrix.adjugate_mul] at h2
  simp [Matrix.smul_apply, Matrix.one_apply] at h2
  have hk : g k = 0 := by
    rcases Int.isUnit_iff.mp hM with h | h <;> simp_all
  simpa [g] using hk
