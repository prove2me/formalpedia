-- Prove2me | solution 1 for GlobalTheory.ThK.UnipMat.basM_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:45:30.144916+00:00
-- url     : https://prove2.me/submissions/3095d317-efea-4da5-873a-42c7efd16569

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinates
import Theorems.hex_c1.hex_06.Thm_GlobalTheory_ThK_UnipMat_colE_mid
import Theorems.hex_ef.hex_ec.Thm_GlobalTheory_ThK_UnipMat_colE_last
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
namespace GlobalTheory.ThK.UnipMat
theorem _root_.solution {B : Base F E} {d₁ r s i₀ i₁ : ℕ} {W : Spc F E (d₁ + 2)} {W₁ : Spc F E d₁} {H' : Plane E (d₁ + 2) d₁}
    (hW : W.IsSkew σ B r s) (hA : H'.IsAdapted σ B W W₁ i₀ i₁) : IsUnit (basM H') := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro z
  have hz : z ∈ LinearMap.range (basM H').mulVecLin := by
    rw [Matrix.range_mulVecLin]
    have htop := hW.lat.span_eq_top
    have hle : Submodule.span E (W.L : Set (Fin (d₁ + 2) → E)) ≤ Submodule.span E (Set.range (basM H').col) := by
      rw [Submodule.span_le]
      intro y hy
      obtain ⟨s', t, u, -, -, -, rfl⟩ := hA.split y hy
      have hx : H'.x ∈ Submodule.span E (Set.range (basM H').col) := Submodule.subset_span ⟨0, rfl⟩
      have hy' : H'.y ∈ Submodule.span E (Set.range (basM H').col) :=
        Submodule.subset_span ⟨(Fin.last d₁).succ, colE_last H'⟩
      have hι : H'.ι *ᵥ u ∈ Submodule.span E (Set.range (basM H').col) := by
        have hm : H'.ι *ᵥ u ∈ LinearMap.range H'.ι.mulVecLin := ⟨u, rfl⟩
        rw [Matrix.range_mulVecLin] at hm
        refine Submodule.span_le.mpr ?_ hm
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨j.castSucc.succ, colE_mid H' j⟩
      exact add_mem (add_mem (Submodule.smul_mem _ _ hx) hι) (Submodule.smul_mem _ _ hy')
    rw [htop, top_le_iff] at hle
    rw [hle]; trivial
  obtain ⟨v, hv⟩ := hz
  exact ⟨v, hv⟩
end GlobalTheory.ThK.UnipMat
