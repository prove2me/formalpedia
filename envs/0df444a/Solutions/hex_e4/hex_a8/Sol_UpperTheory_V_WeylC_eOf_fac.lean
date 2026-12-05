-- Prove2me | solution 1 for UpperTheory.V.WeylC.eOf_fac
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:36.425822+00:00
-- url     : https://prove2.me/submissions/66b271ec-4c03-4f9b-93a9-be41566e230e

import Mathlib
import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
import Definitions.hex_d2.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_IsTop
import Definitions.hex_6a.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_FacApply
import Theorems.hex_6c.hex_d0.Thm_UpperTheory_V_WeylC_coord_hol
import Theorems.hex_b9.hex_36.Thm_UpperTheory_V_WeylC_dOf_fac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open Classical
theorem solution [IsTotallyComplex E] (P : Weyl.Pre a) (N : ℕ) (τ' τ : E →+* ℂ) (i j : Fin a) :
    eOf (fac P N τ') τ i j =
      if τ' = τ then P.E i j + (if i = j then algebraMap ℂ _ (-(N : ℂ)) else 0) else 0 := by
  have h1 : ∀ x : Cinf E, dOf (fac P N τ') (toL (Matrix.single i j x)) =
      coord τ' x • (P.E i j + (if i = j then algebraMap ℂ _ (-(N : ℂ)) else 0)) := fun x => by
    have e0 : Matrix.of (toL (Matrix.single i j x)) = Matrix.single i j x := rfl
    have e : (Matrix.single i j x).map (coord τ') = coord τ' x • Matrix.single i j 1 := by
      ext k l
      simp [Matrix.single_apply, apply_ite (coord τ')]
    rw [dOf_fac, e0, e, map_smul, Weyl.Pre.E, smul_add, sub_eq_add_neg]
    congr 1
    split_ifs with h
    · subst h; simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
    · simp [h]
  rw [eOf, h1, h1, smul_smul, ← sub_smul, smul_smul, coord_hol]
  split_ifs <;> simp
