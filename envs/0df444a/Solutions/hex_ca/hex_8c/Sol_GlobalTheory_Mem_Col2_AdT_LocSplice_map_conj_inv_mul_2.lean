-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.AdT.LocSplice.map_conj_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T06:27:42.059844+00:00
-- url     : https://prove2.me/submissions/53412d69-ebe8-4f7a-8e7b-fa864c615da0

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevel
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalGroupElementEqLevelComponentBadPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.LocSplice
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (w w' A C : GL (Fin n) R)
    (h : ∀ r s, φ (w.1 r s) = φ (w'.1 r s)) (r s : Fin n) :
    φ ((((A⁻¹ * w * A)⁻¹ * C : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) r s) =
      φ ((((A⁻¹ * w' * A)⁻¹ * C : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) r s) := by
  have hw : Matrix.GeneralLinearGroup.map φ w = Matrix.GeneralLinearGroup.map φ w' :=
    Units.ext (Matrix.ext fun i j => h i j)
  have key : ∀ x : GL (Fin n) R, φ ((x : Matrix (Fin n) (Fin n) R) r s) =
      ((Matrix.GeneralLinearGroup.map φ x : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) r s := fun x => rfl
  rw [key, key]
  simp only [map_mul, map_inv, hw]
