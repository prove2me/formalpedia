-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.third_bwd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:01:08.594602+00:00
-- url     : https://prove2.me/submissions/f476069b-d864-45a8-90f4-36ed0514f043

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
import Theorems.hex_db.hex_56.Thm_GlobalTheory_St_G_ColLevel_Kset_inv
import Theorems.hex_87.hex_ca.Thm_GlobalTheory_St_G_ColLevel_act_frame
import Theorems.hex_69.hex_29.Thm_GlobalTheory_St_G_ColLevel_conj_act
import Theorems.hex_dc.hex_0a.Thm_GlobalTheory_St_G_ColLevel_embA_nat
import Theorems.hex_1f.hex_92.Thm_GlobalTheory_St_G_ColLevel_fmat_Lf
import Theorems.hex_3b.hex_7f.Thm_GlobalTheory_St_G_ColLevel_fmat_inv_mul
import Theorems.hex_cb.hex_5d.Thm_GlobalTheory_St_G_ColLevel_mem_mL
import Theorems.hex_d0.hex_ea.Thm_GlobalTheory_St_G_ColLevel_span_ind
import Theorems.hex_b6.hex_d3.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_add__9ad1a36d8ec4
import Theorems.hex_b9.hex_e8.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_smul__bca96227fa9a
import Theorems.hex_2c.hex_71.Thm_P2M_GlobalTheory_St_G_ColLevel_embA_zero__a23128231ccf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
variable {X u wt ιA}
theorem solution (hι : IsAdeleIso X ιA) {Fr : FrQ D wt} (hL : FrLink X u wt ιA Fr)
    (hΛ : ∀ x, x ∈ hat D.host.F (Mq wt) ↔ embA X wt ιA x ∈ X.B.I.Lf)
    {h : X.B.I.Gf} (hhK : h ∈ X.B.I.Kset)
    {M : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] Ad D.host.F)}
    (hrep : ∀ x, X.B.I.fmat h *ᵥ embA X wt ιA x = embA X wt ιA (M *ᵥ x))
    (i : Fin D.R.k)
    (hv : InModL (hat D.host.F (Mq wt)) X.B.g (Fr.b '' {j | j.1 < i.1}) ((M - 1) *ᵥ Fr.b i)) :
    InMod X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {j | j.1 < i.1})
      ((X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i) := by
  have hxK : X.xu u ∈ X.B.I.Kset := X.xu_K u
  have hxi := Kset_inv hxK
  let Wb : Submodule (IntAf X.B.I.F X.B.I.E) (VA X.B.I) :=
    Submodule.span (IntAf X.B.I.F X.B.I.E) (X.bw '' {j | j.1 < i.1}) ⊔ mL X.B.I X.B.g
  have hmL : ∀ t ∈ X.B.I.Lf, (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.B.I.fmat (X.xu u)⁻¹ *ᵥ t) ∈ Wb :=
    fun t ht => Submodule.mem_sup_right ((mem_mL _).2 ⟨_, fmat_Lf hxi ht, rfl⟩)
  obtain ⟨s, hs, z, hz, e⟩ := hv
  have hspan : X.B.I.fmat (X.xu u)⁻¹ *ᵥ embA X wt ιA s ∈ Wb := by
    refine span_ind (fun s => X.B.I.fmat (X.xu u)⁻¹ *ᵥ embA X wt ιA s ∈ Wb) ?_ ?_ ?_ ?_ hs
    · show _ ∈ Wb
      rw [embA_zero', Matrix.mulVec_zero]; exact Wb.zero_mem
    · intro a b ha hb
      show _ ∈ Wb
      rw [embA_add', Matrix.mulVec_add]; exact Wb.add_mem ha hb
    · intro r a ha
      have hr : ιA.symm (r : D.host.E ⊗[D.host.F] Ad D.host.F) ∈ IntAf X.B.I.F X.B.I.E :=
        (hι.2 _).2 (by rw [RingEquiv.apply_symm_apply]; exact r.2)
      show _ ∈ Wb
      rw [embA_smul', Matrix.mulVec_smul]
      exact Wb.smul_mem (⟨_, hr⟩ : IntAf X.B.I.F X.B.I.E) ha
    · rintro _ ⟨j, hj, rfl⟩
      obtain ⟨l, hl, e⟩ := (mem_mL _).1 (hL.2.1 j)
      have e' : embA X wt ιA (Fr.b j) = X.B.I.fmat (X.xu u) *ᵥ X.bw j +
          (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • l := by rw [← e]; abel
      show _ ∈ Wb
      rw [e', Matrix.mulVec_add, Matrix.mulVec_mulVec, fmat_inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul]
      exact Wb.add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩)) (hmL l hl)
  obtain ⟨l, hl, e2⟩ := act_frame hL hhK hrep i
  have e3 : (X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i =
      X.B.I.fmat (X.xu u)⁻¹ *ᵥ embA X wt ιA s +
        (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.B.I.fmat (X.xu u)⁻¹ *ᵥ embA X wt ιA z) +
        -((X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.B.I.fmat (X.xu u)⁻¹ *ᵥ l)) := by
    have e4 : (X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i = X.B.I.fmat (X.xu u)⁻¹ *ᵥ
        ((X.B.I.fmat h - 1) *ᵥ (X.B.I.fmat (X.xu u) *ᵥ X.bw i)) := by
      rw [← conj_act, Matrix.mulVec_mulVec _ (X.B.I.fmat (X.xu u)⁻¹) (X.B.I.fmat (X.xu u)), fmat_inv_mul,
        Matrix.one_mulVec]
    have e5 : embA X wt ιA ((M - 1) *ᵥ Fr.b i) = embA X wt ιA s +
        (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • embA X wt ιA z := by
      rw [e, embA_add', embA_nat]
    rw [e4, e2, e5, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      sub_eq_add_neg]
  have hmem : (X.B.I.fmat ((X.xu u)⁻¹ * h * X.xu u) - 1) *ᵥ X.bw i ∈ Wb := by
    rw [e3]
    exact Wb.add_mem (Wb.add_mem hspan (hmL _ ((hΛ z).1 hz))) (Wb.neg_mem (hmL l hl))
  have hle : Wb ≤ Submodule.span (IntAf X.B.I.F X.B.I.E) (Set.range X.e0 ∪ X.bw '' {j | j.1 < i.1}) ⊔
      mL X.B.I X.B.g := sup_le_sup_right (Submodule.span_mono Set.subset_union_right) _
  exact hle hmem
