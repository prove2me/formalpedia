-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.aff_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:58.1316+00:00
-- url     : https://prove2.me/submissions/e71b5c5c-53da-4e77-a499-9b7d528ed28e

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Affine
import Theorems.hex_2b.hex_3d.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_alg_inj
import Theorems.hex_23.hex_3d.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_toK_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (π : 𝓞 L) (hπ : Prime π) (n r : ℕ) (hn : 1 ≤ n) (c : Gm L (n + r)) (i : Fin r)
    (hi : ((c⁻¹ : Gm L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L)) (Fin.natAdd n i) ⟨0, by omega⟩ ∉
      Ideal.span {π}) :
    ∃ (y : Fin (n + r) → L) (G : GK L (n + r)) (γ : Gm L (n + r)),
      (G : Matrix (Fin (n + r)) (Fin (n + r)) L) =
        1 + vecMulVec (y - Pi.single (Fin.natAdd n i) 1) (Pi.single (Fin.natAdd n i) 1) ∧
      toK L (n + r) γ = qel L (n + r) π hπ.ne_zero * toK L (n + r) c * G := by
  have hmax : (Ideal.span {π}).IsMaximal :=
    ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ).isMaximal
      (by simpa [Ideal.span_singleton_eq_bot] using hπ.ne_zero)
  obtain ⟨u, j0, hj0, hu⟩ := hmax.exists_inv hi
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hj0
  obtain ⟨o, ho⟩ : ∃ o : Fin (n + r), o = ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + r), p = Fin.natAdd n i := ⟨_, rfl⟩
  rw [← ho, ← hp] at hu
  rw [← hp]
  set alg := algebraMap (𝓞 L) L with halg
  have hπL : alg π ≠ 0 := (map_ne_zero_iff _ aff_alg_inj).mpr hπ.ne_zero
  set cL : Matrix (Fin (n + r)) (Fin (n + r)) L := (toK L (n + r) c : Matrix (Fin (n + r)) (Fin (n + r)) L) with hcL
  set ciL : Matrix (Fin (n + r)) (Fin (n + r)) L := (toK L (n + r) c⁻¹ : Matrix (Fin (n + r)) (Fin (n + r)) L) with hciL
  set e : Fin (n + r) → L := Pi.single p 1 with he
  set vL : Fin (n + r) → L := ciL *ᵥ Pi.single o 1 with hvL
  set y : Fin (n + r) → L := ((alg π)⁻¹ * alg u) • vL + alg s • e with hy
  have hcci : cL * ciL = 1 := by
    rw [hcL, hciL, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hvp : vL p = alg (((c⁻¹ : Gm L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L)) p o) := by
    rw [hvL, Matrix.mulVec_single_one]; rfl
  have hyp : y p = (alg π)⁻¹ := by
    have h := congrArg alg hu
    simp only [map_add, map_mul, map_one] at h
    rw [hy, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hvp, he, Pi.single_eq_same, smul_eq_mul, smul_eq_mul]
    field_simp
    try linear_combination h
  have hdet : (1 + vecMulVec (y - e) e).det ≠ 0 := by
    have h1 : vecMulVec (y - e) e = replicateCol Unit (y - e) * replicateRow Unit e := by
      ext a b; simp [vecMulVec_apply, Matrix.mul_apply]
    rw [h1, det_one_add_replicateCol_mul_replicateRow]
    have h2 : e ⬝ᵥ (y - e) = y p - 1 := by
      simp [he, dotProduct, Pi.single_apply]
    rw [h2, hyp]; simp [hπL]
  refine ⟨y, GeneralLinearGroup.mkOfDetNeZero _ hdet, ?_⟩

  set qO : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L) := diagonal fun a => if (a : ℕ) = 0 then π else 1 with hqO
  set eO : Fin (n + r) → 𝓞 L := Pi.single p 1 with heO
  set zO : Fin (n + r) → 𝓞 L := Pi.single o u + (s - 1) • ((qO * (c : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L))) *ᵥ eO) with hzO
  set γM : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L) := qO * (c : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L)) + vecMulVec zO eO with hγM
  have hqM : ((qel L (n + r) π hπ.ne_zero : GK L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) L) = qO.map alg := by
    rw [hqO, Matrix.diagonal_map (map_zero _)]
    show diagonal _ = _
    congr 1
    funext a
    split_ifs <;> first | rfl | simp
  have hQ : (qO * (c : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L))).map alg =
      ((qel L (n + r) π hπ.ne_zero : GK L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) L) * cL := by
    rw [Matrix.map_mul, hqM]; rfl
  have he' : (fun a => alg (eO a)) = e := by
    funext a; rw [heO, he, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
  have h1 : cL *ᵥ vL = Pi.single o 1 := by rw [hvL, Matrix.mulVec_mulVec, hcci, Matrix.one_mulVec]
  have h2 : cL *ᵥ y = ((alg π)⁻¹ * alg u) • Pi.single o 1 + alg s • (cL *ᵥ e) := by
    rw [hy, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1]
  have h3 : ((qel L (n + r) π hπ.ne_zero : GK L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) L) *ᵥ Pi.single o (1 : L) =
      Pi.single o (alg π) := by
    rw [hqM, hqO, Matrix.diagonal_map (map_zero _), diagonal_mulVec_single]
    congr 1
    simp [ho]
  have h4 : (((qel L (n + r) π hπ.ne_zero : GK L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) L) * cL) *ᵥ (y - e) =
      fun a => alg (zO a) := by
    rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h3,
      Matrix.mulVec_mulVec]
    funext a
    have h5 : alg (((qO * (c : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L))) *ᵥ eO) a) =
        ((((qel L (n + r) π hπ.ne_zero : GK L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) L) * cL) *ᵥ e) a := by
      rw [RingHom.map_mulVec, hQ]
      congr 1
      try exact he'
    rw [hzO, Pi.add_apply, Pi.smul_apply, map_add, smul_eq_mul, map_mul, h5, map_sub, map_one]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
    split_ifs
    · field_simp
      try ring
    · simp
      try ring
  have hγdet : IsUnit γM.det := by
    have h6 : γM.map alg = ((qel L (n + r) π hπ.ne_zero : GK L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) L) * cL *
        (1 + vecMulVec (y - e) e) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, h4, hγM, Matrix.map_add _ (map_add alg), hQ]
      congr 1
      ext a b
      simp only [Matrix.map_apply, vecMulVec_apply, map_mul]
      rw [← he']
    have h7 : alg γM.det = alg (c : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L)).det := by
      rw [RingHom.map_det, RingHom.map_det]
      show (γM.map alg).det = (cL).det
      rw [h6, Matrix.det_mul, Matrix.det_mul, hqM, hqO, Matrix.diagonal_map (map_zero _), Matrix.det_diagonal]
      have h8 : (1 + vecMulVec (y - e) e).det = (alg π)⁻¹ := by
        have h1 : vecMulVec (y - e) e = replicateCol Unit (y - e) * replicateRow Unit e := by
          ext a b; simp [vecMulVec_apply, Matrix.mul_apply]
        rw [h1, det_one_add_replicateCol_mul_replicateRow]
        have h2 : e ⬝ᵥ (y - e) = y p - 1 := by
          simp [he, dotProduct, Pi.single_apply]
        rw [h2, hyp]; ring
      rw [h8, Finset.prod_eq_single o]
      · simp [ho]
        field_simp
      · intro b _ hb
        have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext (by rw [h, ho]))
        simp [this]
      · simp
    rw [aff_alg_inj h7]
    exact (Matrix.isUnits_det_units c)
  refine ⟨GeneralLinearGroup.mk'' γM hγdet, rfl, ?_⟩
  refine Matrix.GeneralLinearGroup.ext fun a b => ?_
  rw [aff_toK_val]
  have h6 : γM.map alg = ((qel L (n + r) π hπ.ne_zero : GK L (n + r)) : Matrix (Fin (n + r)) (Fin (n + r)) L) * cL *
      (1 + vecMulVec (y - e) e) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, h4, hγM, Matrix.map_add _ (map_add alg), hQ]
    congr 1
    ext a b
    simp only [Matrix.map_apply, vecMulVec_apply, map_mul]
    rw [← he']
  have h9 := congrArg (fun M => M a b) h6
  simp only [Matrix.map_apply] at h9
  exact h9
end PositivityTheory.KB.AffineStabilizerVanishing
