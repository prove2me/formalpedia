-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.th_CH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T21:05:39.818751+00:00
-- url     : https://prove2.me/submissions/b8e1f7cf-749e-40e9-acb4-bfaaeca909a9

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
import Theorems.hex_39.hex_3d.Thm_UpperTheory_V_Pr_Thick_charpoly_th
import Theorems.hex_bf.hex_d0.Thm_UpperTheory_V_Pr_Thick_th_aeval
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
namespace UpperTheory.V.Pr.Thick
section Th
variable {n : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]
private theorem th_map_coeffAddMonoidHom_eq_coeff_th {n m : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]
    (f : A →+* Q) (σ : G →* Matrix (Fin n) (Fin n) Q) (β : Fin m →₀ ℕ)
    (x : MonoidAlgebra (MvPolynomial (Fin m) A) G) (i k : Fin n) :
    th f σ (MonoidAlgebra.map (MvPolynomial.coeffAddMonoidHom β) x) i k =
      MvPolynomial.coeff β (th (MvPolynomial.map f)
        ((MvPolynomial.C : Q →+* MvPolynomial (Fin m) Q).mapMatrix.toMonoidHom.comp σ) x i k) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply, ha, hb,
      MvPolynomial.coeff_add]
  | single g p =>
    simp only [MonoidAlgebra.map_single, th_single]
    simp [mul_comm (MvPolynomial.map f p), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
end Th
section Field
variable {κ K G : Type} [Field κ] [Field K] [Group G]
end Field
section Unip
variable {l : ℕ} [Fact l.Prime] {G : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ}
  {r : Resid G O n} (B : UniversalOrdinaryDeterminantRing r) {Q : Type} [CommRing Q] [IsLocalRing Q]
end Unip
end UpperTheory.V.Pr.Thick
end
end

set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
variable {n : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]
namespace UpperTheory.V.Pr.Thick
theorem _root_.solution {D : GDet n A G} {f : A →+* Q} {σ : G →* Matrix (Fin n) (Fin n) Q}
    (h : D.map f = GDet.ofRep σ) {z : MonoidAlgebra A G} (hz : z ∈ D.CH) : th f σ z = 0 := by
  obtain ⟨m, y, β, hz⟩ := hz
  set F := MvPolynomial.map (σ := Fin m) f
  set σ' := (MvPolynomial.C : Q →+* MvPolynomial (Fin m) Q).mapMatrix.toMonoidHom.comp σ
  have hD : (D.map (MvPolynomial.C : A →+* MvPolynomial (Fin m) A)).map F = GDet.ofRep σ' := by
    show D.map ((MvPolynomial.map f).comp MvPolynomial.C) = _
    rw [MvPolynomial.map_comp_C]
    show (D.map f).map MvPolynomial.C = _
    rw [h]
    rfl
  have h0 : th F σ' (aeval (GDet.gen y) ((D.map MvPolynomial.C).chi (GDet.gen y))) = 0 := by
    rw [th_aeval, ← charpoly_th hD, Matrix.aeval_self_charpoly]
  have hz' : z = MonoidAlgebra.map (MvPolynomial.coeffAddMonoidHom β)
      (aeval (GDet.gen y) ((D.map MvPolynomial.C).chi (GDet.gen y))) := by
    ext g
    simp [hz g]
  ext i k
  rw [hz', th_map_coeffAddMonoidHom_eq_coeff_th, h0]
  simp
end UpperTheory.V.Pr.Thick
