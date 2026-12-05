-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.proj_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:03:07.198613+00:00
-- url     : https://prove2.me/submissions/c6124702-5836-45bb-a58a-44cecd4ca692

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Theorems.hex_84.hex_0e.Thm_GlobalTheory_St_G_ColLevel_bezout_in
import Theorems.hex_dc.hex_0a.Thm_GlobalTheory_St_G_ColLevel_embA_nat
import Theorems.hex_1f.hex_92.Thm_GlobalTheory_St_G_ColLevel_fmat_Lf
import Theorems.hex_a9.hex_b4.Thm_GlobalTheory_St_G_ColLevel_inModL_add
import Theorems.hex_5f.hex_73.Thm_GlobalTheory_St_G_ColLevel_inModL_nat
import Theorems.hex_42.hex_f3.Thm_GlobalTheory_St_G_ColLevel_inModL_of_mem
import Theorems.hex_16.hex_fb.Thm_GlobalTheory_St_G_ColLevel_inModL_of_mul
import Theorems.hex_23.hex_4e.Thm_GlobalTheory_St_G_ColLevel_inModL_smul
import Theorems.hex_7b.hex_6c.Thm_GlobalTheory_St_G_ColLevel_inModL_zero
import Theorems.hex_cb.hex_5d.Thm_GlobalTheory_St_G_ColLevel_mem_mL
import Theorems.hex_d7.hex_9c.Thm_GlobalTheory_St_G_ColLevel_proj_lift
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.ColLevel
section Cols
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
private theorem portHelper9ad1a36d8ec4 (x y : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) :
    embA X wt ιA (x + y) = embA X wt ιA x + embA X wt ιA y := by
  simp [embA, add_smul, Finset.sum_add_distrib]
end Cols
end GlobalTheory.St.G.ColLevel
end
end


section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.ColLevel
section Cols
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
private theorem portHelper8340fb9eeaa1 (x : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) :
    embA X wt ιA (-x) = -embA X wt ιA x := by
  simp [embA, Finset.sum_neg_distrib]
end Cols
end GlobalTheory.St.G.ColLevel
end
end


section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.ColLevel
section Cols
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
private theorem portHelperbca96227fa9a (a : D.host.E ⊗[D.host.F] Ad D.host.F)
    (x : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) :
    embA X wt ιA (a • x) = ιA.symm a • embA X wt ιA x := by
  simp [embA, Finset.smul_sum, mul_smul]
end Cols
end GlobalTheory.St.G.ColLevel
end
end


section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G.ColLevel
section Cols
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
private theorem portHelpera23128231ccf : embA X wt ιA 0 = 0 := by
  simp [embA]
end Cols
end GlobalTheory.St.G.ColLevel
end
end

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
    (hinj : Function.Injective (embA X wt ιA))
    {c : ℕ} {p : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I}
    (himg : ∀ y, ∃ x, p y = embA X wt ιA x)
    (hfix : ∀ x, p (embA X wt ιA x) = embA X wt ιA x)
    (hpL : ∀ y ∈ X.B.I.Lf, (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y ∈ X.B.I.Lf)
    (hpe : ∀ a, p (incl X.B.I (X.eR a)) = 0)
    (i : Fin D.R.k) {v : VA X.B.I}
    (hv : InMod X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {j | j.1 < i.1}) v) :
    ∃ x, InModL (hat D.host.F (Mq wt)) X.B.g (Fr.b '' {j | j.1 < i.1}) x ∧
      embA X wt ιA x = (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p (X.B.I.fmat (X.xu u) *ᵥ v) := by
  have hxK : X.xu u ∈ X.B.I.Kset := X.xu_K u
  let W : Submodule (IntAf X.B.I.F X.B.I.E) (VA X.B.I) :=
    { carrier := {v | ∃ x, InModL (hat D.host.F (Mq wt)) X.B.g (Fr.b '' {j | j.1 < i.1}) x ∧
        embA X wt ιA x = (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p (X.B.I.fmat (X.xu u) *ᵥ v)}
      zero_mem' := ⟨0, inModL_zero, by simp [GlobalTheory.St.G.ColLevel.portHelpera23128231ccf]⟩
      add_mem' := by
        rintro a b ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
        exact ⟨x + y, inModL_add hx hy, by rw [GlobalTheory.St.G.ColLevel.portHelper9ad1a36d8ec4, ex, ey, Matrix.mulVec_add, map_add, smul_add]⟩
      smul_mem' := by
        rintro r a ⟨x, hx, ex⟩
        refine ⟨ιA r • x, inModL_smul (⟨ιA r, (hι.2 r).1 r.2⟩ : OAd D.host.F D.host.E) hx, ?_⟩
        rw [GlobalTheory.St.G.ColLevel.portHelperbca96227fa9a, RingEquiv.symm_apply_apply, ex, Subring.smul_def, Matrix.mulVec_smul, map_smul,
          smul_comm] }
  have hgen : ∀ l ∈ X.B.I.Lf, ∃ z ∈ hat D.host.F (Mq wt), embA X wt ιA z =
      (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p (X.B.I.fmat (X.xu u) *ᵥ l) :=
    fun l hl => proj_lift hΛ himg hpL (fmat_Lf hxK hl)
  have hle : Submodule.span (IntAf X.B.I.F X.B.I.E) (Set.range X.e0 ∪ X.bw '' {j | j.1 < i.1}) ⊔
      mL X.B.I X.B.g ≤ W := by
    refine sup_le (Submodule.span_le.2 ?_) ?_
    · rintro _ (⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
      · obtain ⟨ca, hca, hm⟩ := (X.basisApprox a).1
        obtain ⟨l, hl, e⟩ := (mem_mL _).1 hm
        obtain ⟨x0, hx0, ex0⟩ := hgen _ (X.vectorsInLattice.1 a).1
        obtain ⟨z1, hz1, ez1⟩ := hgen _ hl
        have e1 : (ca : D.host.E ⊗[D.host.F] Ad D.host.F) • x0 =
            (X.B.g : D.host.E ⊗[D.host.F] Ad D.host.F) • z1 := by
          apply hinj
          rw [embA_nat, embA_nat, ex0, ez1]
          have e2 := congrArg (fun t => p (X.B.I.fmat (X.xu u) *ᵥ t)) e
          have hpa : p (incl X.B.I (crdOf X.B.I X.ιE X.bas (X.eX a))) = 0 := hpe a
          simp only [Matrix.mulVec_smul, map_smul, Matrix.mulVec_sub, map_sub] at e2
          rw [(X.xu_fix u a).1, hpa, sub_zero] at e2
          rw [smul_comm (ca : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F), e2, smul_comm]
        obtain ⟨z', hz', e'⟩ := bezout_in hca hx0 hz1 e1
        change ∃ x, _ ∧ _
        exact ⟨x0, by rw [e']; exact inModL_of_mul hz', ex0⟩
      · obtain ⟨l, hl, e⟩ := (mem_mL _).1 (hL.2.1 j)
        have e' : X.B.I.fmat (X.xu u) *ᵥ X.bw j = embA X wt ιA (Fr.b j) -
            (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • l := by rw [← e]; abel
        obtain ⟨z, hz, ez⟩ := proj_lift hΛ himg hpL hl
        change ∃ x, _ ∧ _
        refine ⟨(c : D.host.E ⊗[D.host.F] Ad D.host.F) • Fr.b j +
          (X.B.g : D.host.E ⊗[D.host.F] Ad D.host.F) • (-z),
          inModL_add (inModL_nat c (inModL_of_mem ⟨j, hj, rfl⟩))
            (inModL_of_mul (Submodule.neg_mem _ hz)), ?_⟩
        rw [GlobalTheory.St.G.ColLevel.portHelper9ad1a36d8ec4, embA_nat, embA_nat, GlobalTheory.St.G.ColLevel.portHelper8340fb9eeaa1, ez, e', map_sub, map_smul, hfix, smul_sub,
          smul_neg, smul_comm (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F), sub_eq_add_neg]
    · intro t ht
      obtain ⟨l, hl, rfl⟩ := (mem_mL _).1 ht
      obtain ⟨z, hz, ez⟩ := hgen _ hl
      change ∃ x, _ ∧ _
      refine ⟨(X.B.g : D.host.E ⊗[D.host.F] Ad D.host.F) • z, inModL_of_mul hz, ?_⟩
      rw [embA_nat, ez, Matrix.mulVec_smul, map_smul, smul_comm]
  exact hle hv
