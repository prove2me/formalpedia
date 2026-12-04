-- Prove2me | solution 1 for GlobalTheory.DetInv.isShift_of_iota_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:16.36883+00:00
-- url     : https://prove2.me/submissions/9213c766-ed54-480d-a744-e364a1d8a0d0

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRankStatement
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrderStatement
import Definitions.hex_33.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigenStatement
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonicalStatement
import Definitions.hex_e0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantValuation
import Theorems.hex_21.hex_06.Thm_P2M_GlobalTheory_ShiftLam__Multi_sum_smul_bfa9d1ec2ae9
import Theorems.hex_7e.hex_82.Thm_GlobalTheory_ShiftLam_val_le_of_image_subset
import Theorems.hex_1a.hex_d7.Thm_GlobalTheory_ShiftLam_ringHom_eq_of_apply_gen
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_T_dvr_alpha_determinant_order
import Theorems.hex_d7.hex_96.Thm_GlobalTheory_T_dvr_determinant_frame_rank
import Theorems.hex_e6.hex_c3.Thm_GlobalTheory_T_dvr_determinant_product_orders
import Theorems.hex_24.hex_d2.Thm_GlobalTheory_T_exists_basis_quotient_lattice_eigen
import Theorems.hex_e6.hex_21.Thm_GlobalTheory_T_sandwich_datum_eigen_multiplicity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (α : Λ), Algebra.adjoin ℤ_[p] {α} = ⊤ → ∀ (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N → ∀ (D : Datum ε h Λ) (τ : Λ →+* O) ι (lam : C), IsIota C D τ N ι → ι '' (detLattice C (actT D) τ N : Set (detLine C (actT D) τ N)) = (fun w => lam • w) '' (detLattice C (actH D) τ N : Set (detLine C (actH D) τ N)) → IsShift C v D τ (v lam * (∏ᶠ σ : {σ : Λ →+* O // σ ≠ τ}, v (algebraMap O C (τ α) - algebraMap O C (σ.1 α)) ^ D.lieRank σ.1)⁻¹) := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ α hα N h hh D τ ι lam hι hlat
  unfold IsShift
  intro a b x g m k hx hgx hm hkm
  obtain ⟨ha, hab, hy⟩ := GlobalTheory.T.dvr_determinant_frame_rank p C v O hv ε hε Λ N h hh D τ a b x _ _ hx hgx hkm
  subst hab
  choose y hy using hy
  obtain ⟨X, hX1, hX2, -, hXdet⟩ := GlobalTheory.T.dvr_determinant_product_orders p C v O hv ε hε Λ a b h D τ _ _ hgx hkm
  have hmem : ∀ j, m j ∈ eig C (actH D) τ := fun j => by
    have : m j ∈ filQuot C D τ := hm.2 ▸ Submodule.subset_span ⟨j, rfl⟩
    exact this.1
  let z : Fin (a + b) → eig C (actH D) τ := Fin.append y (fun j => ⟨m j, hmem j⟩)
  have hz1 : ∀ i, z (Fin.castAdd b i) = y i := fun i => Fin.append_left _ _ _
  have hz2 : ∀ j, (z (Fin.natAdd a j) : Fin h → C) = m j := fun j => by
    simp [z, Fin.append_right]
  obtain ⟨c, hc, hcz⟩ := GlobalTheory.T.dvr_alpha_determinant_order p C v O hv ε hε Λ α hα a b h hh D τ z
    (by convert hx using 1; funext i; rw [hz1, hy]) (by convert hm using 1; funext j; exact hz2 j)
  let M : Matrix (Fin (a + b)) (Fin (a + b)) C :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 0 k)
  have hM : M.det = g.det * k.det := by
    simp only [M, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  let Y : Fin (a + b) → eig C (actH D) τ := fun i => ∑ j, M i j • z j
  have hY1 : ∀ i, Y (Fin.castAdd b i) = ∑ j, g i j • y j := fun i => by
    simp [Y, M, Fin.sum_univ_add, hz1]
  have hY2 : ∀ i, Y (Fin.natAdd a i) = ∑ j, k i j • z (Fin.natAdd a j) := fun i => by
    simp [Y, M, Fin.sum_univ_add]
  have hιX : ι (exteriorPower.ιMulti C (a + b) X) = exteriorPower.ιMulti C (a + b) Y := by
    apply hι
    · intro i hi
      rw [← ha] at hi
      obtain ⟨i', rfl⟩ : ∃ i' : Fin a, Fin.castAdd b i' = i := ⟨⟨i, hi⟩, rfl⟩
      rw [hX1, hY1]
      simp [hy]
    · intro i hi
      rw [← ha] at hi
      obtain ⟨i', rfl⟩ : ∃ i' : Fin b, Fin.natAdd a i' = i :=
        ⟨⟨i - a, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [hX2, hY2]
      simp [hz2]
  have hYz : exteriorPower.ιMulti C (a + b) Y =
      (g.det * k.det) • exteriorPower.ιMulti C (a + b) z := by
    rw [← hM]; exact GlobalTheory.ShiftLam.ιMulti_sum_smul M z
  have himg : ι '' (detLattice C (actT D) τ (a + b) : Set (detLine C (actT D) τ (a + b))) =
      (fun w => (g.det * k.det) • w) ''
        (Submodule.span O {exteriorPower.ιMulti C (a + b) z} : Set (detLine C (actH D) τ (a + b))) := by
    rw [hXdet]
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hu
      refine ⟨o • exteriorPower.ιMulti C (a + b) z,
        Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      show _ = ι _
      rw [LinearMap.map_smul_of_tower, hιX, hYz, smul_comm]
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hu
      refine ⟨o • exteriorPower.ιMulti C (a + b) X,
        Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      show ι _ = _
      rw [LinearMap.map_smul_of_tower, hιX, hYz, smul_comm]
  obtain ⟨hind, hsup, hrk⟩ := (GlobalTheory.T.sandwich_datum_eigen_multiplicity p C v O hv ε hε Λ (a + b) h hh D).2
  obtain ⟨e, -, -, he, hdet⟩ := GlobalTheory.T.exists_basis_quotient_lattice_eigen C v O Λ h (a + b) hv (actH D) τ hind hsup (hrk τ)
  have hfin : (fun w => (g.det * k.det * c) • w) ''
      (Submodule.span O {exteriorPower.ιMulti C (a + b) e} : Set (detLine C (actH D) τ (a + b))) =
      (fun w => lam • w) ''
      (Submodule.span O {exteriorPower.ιMulti C (a + b) e} : Set (detLine C (actH D) τ (a + b))) := by
    rw [← hdet, ← hlat, himg, hcz, Set.image_image]
    simp only [smul_smul]
  have hval : v (g.det * k.det * c) = v lam :=
    le_antisymm (GlobalTheory.ShiftLam.val_le_of_image_subset v hv he hfin.subset)
      (GlobalTheory.ShiftLam.val_le_of_image_subset v hv he hfin.symm.subset)
  have hc0 : v c ≠ 0 := by
    rw [hc]
    refine finprod_induction (fun t : NNReal => t ≠ 0) one_ne_zero (fun s t => mul_ne_zero) ?_
    intro σ
    refine pow_ne_zero _ ((Valuation.ne_zero_iff v).2 (sub_ne_zero.2 fun hst => σ.2 ?_))
    exact GlobalTheory.ShiftLam.ringHom_eq_of_apply_gen α hα σ.1 τ (hv.hom_inj hst).symm
  rw [← hc, ← hval, map_mul, map_mul, mul_inv_cancel_right₀ hc0]
end GlobalTheory.DetInv
