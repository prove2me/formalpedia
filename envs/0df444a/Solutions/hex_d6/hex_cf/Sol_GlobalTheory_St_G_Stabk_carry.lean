-- Prove2me | solution 1 for GlobalTheory.St.G.Stabk.carry
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:28:09.867775+00:00
-- url     : https://prove2.me/submissions/eb457fe9-ad60-4100-b922-b3c37bbe8933

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_78.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinkUnique
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGram
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
import Definitions.hex_d2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MiddleLatticeSelfDualAnisotropicPairingStatement
import Definitions.hex_63.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedColumnLatticeHasLevelAndDualGeneratorStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLattice
import Theorems.hex_89.hex_86.Thm_GlobalTheory_St_G_Stabk_decomp
import Theorems.hex_be.hex_d0.Thm_GlobalTheory_St_G_Stabk_dual_iff
import Theorems.hex_49.hex_ac.Thm_GlobalTheory_St_G_Stabk_fix_comb
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_St_G_Stabk_ic_add
import Theorems.hex_63.hex_f1.Thm_GlobalTheory_St_G_Stabk_ic_smul
import Theorems.hex_73.hex_7f.Thm_GlobalTheory_St_G_Stabk_key0
import Theorems.hex_22.hex_81.Thm_GlobalTheory_St_G_Stabk_key1
import Theorems.hex_57.hex_8c.Thm_GlobalTheory_St_G_Stabk_mulVec_span
import Theorems.hex_c4.hex_63.Thm_GlobalTheory_St_G_Stabk_ratA_mem
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_St_G_Stabk_smul_mem_subring
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_T_adelicColumnLattice_eq_spanPart_transportedFrame
import Theorems.hex_1f.hex_22.Thm_GlobalTheory_T_transported_column_lattice_has_level_and_dual_generator
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Stabk
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
variable {X u}
variable {wt} {ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F}
theorem solution (hw : WittX X u wt) (hι : IsAdeleIso X ιA) (h : Hfin X u)
    (Yc : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] Ad D.host.F))
    (hrep : ∀ x, X.B.I.fmat (h : X.B.I.Gf) *ᵥ embA X wt ιA x = embA X wt ιA (Yc *ᵥ x))
    (hst : ∀ x ∈ hat D.host.F (Mq wt), Yc *ᵥ x ∈ hat D.host.F (Mq wt))
    (hq : ∀ x, (∀ z ∈ hat D.host.F (Mq wt), hR (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (Ad D.host.F) z x ∈
        OAd D.host.F D.host.E) → (Yc - 1) *ᵥ x ∈ hat D.host.F (Mq wt)) :
    ∀ v ∈ X.B.I.Lf, X.B.I.fmat (h : X.B.I.Gf) *ᵥ v ∈ X.B.I.Lf := by
  obtain ⟨hTL, x₀, hx₀, h1, d, hd, hdx, -⟩ := GlobalTheory.T.transported_column_lattice_has_level_and_dual_generator D X u wt hw
  obtain ⟨hembL, -, -, -, -, -⟩ := GlobalTheory.T.adelicColumnLattice_eq_spanPart_transportedFrame D X u wt ιA hw hι
  intro v hv
  refine mulVec_span X.B.I.Lf
    (Set.range fun x : X.B.I.L => fun i => Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) ((x : Fin X.B.I.n → X.B.I.E) i))
    (X.B.I.fmat (h : X.B.I.Gf)) ?_ v hv
  rintro _ ⟨⟨x, hxL⟩, rfl⟩
  have hyL0 : (∑ i, X.ιE (x i) • X.bas i) ∈ (VS D).L0 := (X.L_eq x).1 hxL
  have hcy : X.crd (∑ i, X.ιE (x i) • X.bas i) = x := by
    funext i
    simp [HidaSetting.crd, crdOf, Finsupp.single_apply]
  have hgen : ic X (∑ i, X.ιE (x i) • X.bas i) = fun i => Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (x i) := by
    unfold ic incl
    rw [hcy]
  obtain ⟨c, c', s, w, hs, hwM, hyeq⟩ := decomp X u wt hw hx₀ h1 hyL0
  have hA : (Yc - 1) *ᵥ ratA w ∈ hat D.host.F (Mq wt) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact Submodule.sub_mem _ (hst _ (ratA_mem hwM)) (ratA_mem hwM)
  have hB : (Yc - 1) *ᵥ ratA d ∈ hat D.host.F (Mq wt) := hq _ ((dual_iff hTL (ratA d)).1 (ratA_mem hd))
  have hS : Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) s ∈ IntAf X.B.I.F X.B.I.E :=
    Subring.subset_closure (Or.inl ⟨⟨s, hs⟩, rfl⟩)
  have key : X.B.I.fmat (h : X.B.I.Gf) *ᵥ ic X (∑ i, X.ιE (x i) • X.bas i) =
      ic X (∑ i, X.ιE (x i) • X.bas i) +
        Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) s • embA X wt ιA ((Yc - 1) *ᵥ ratA d) +
        embA X wt ιA ((Yc - 1) *ᵥ ratA w) := by
    rw [key1 hι h Yc hrep d x₀ _ hdx, key0 hι h Yc hrep w, hyeq,
      ic_add X (∑ a, c a • X.eX a + ∑ a, c' a • X.fY a + X.ιE s • x₀) (∑ j, w j • qFr wt j),
      ic_add X (∑ a, c a • X.eX a + ∑ a, c' a • X.fY a) (X.ιE s • x₀), ic_smul X (X.ιE s) x₀,
      RingEquiv.symm_apply_apply, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, fix_comb h c c',
      smul_sub]
    abel
  show X.B.I.fmat (h : X.B.I.Gf) *ᵥ (fun i => Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (x i)) ∈ X.B.I.Lf
  rw [← hgen, key]
  refine X.B.I.Lf.add_mem (X.B.I.Lf.add_mem ?_ ?_) ((hembL _).1 hA)
  · rw [hgen]
    exact Submodule.subset_span ⟨⟨x, hxL⟩, rfl⟩
  · exact smul_mem_subring X.B.I.Lf hS ((hembL _).1 hB)
