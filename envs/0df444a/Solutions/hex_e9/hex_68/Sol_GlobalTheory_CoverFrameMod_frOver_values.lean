-- Prove2me | solution 1 for GlobalTheory.CoverFrameMod.frOver_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:37:41.438563+00:00
-- url     : https://prove2.me/submissions/660444c3-3597-4673-8576-6475514b81d5

import Mathlib
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CabsGenEqOneOfNormPin
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGenEqOneOfFrOver
import Theorems.hex_29.hex_e7.Thm_GlobalTheory_CoverFrameMod_mem_div
import Theorems.hex_ca.hex_33.Thm_GlobalTheory_CoverFrameMod_val_ne
import Theorems.hex_6e.hex_c2.Thm_GlobalTheory_CoverFrameMod_val_pgen
import Theorems.hex_7d.hex_82.Thm_GlobalTheory_CoverFrameMod_val_pmaps
import Theorems.hex_55.hex_83.Thm_GlobalTheory_CoverFrameMod_val_rel
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_CubTransport_val_pmaps
import Theorems.hex_97.hex_59.Thm_GlobalTheory_FrameLift_frOver_iff
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_2d.hex_c7.Thm_GlobalTheory_GeoLevel_MarkRel_div
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_MoveValues_ev_gm
import Theorems.hex_fa.hex_ff.Thm_GlobalTheory_MoveValues_ev_gs
import Theorems.hex_d2.hex_06.Thm_GlobalTheory_MoveValues_mem_div
import Theorems.hex_78.hex_f6.Thm_GlobalTheory_MoveValues_mem_iff
import Theorems.hex_55.hex_ba.Thm_GlobalTheory_MoveValues_val_ne
import Theorems.hex_b3.hex_a7.Thm_GlobalTheory_MoveValues_val_pgen
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_MoveValues_val_pmaps
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverFrameMod
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.MoveValues (cpt ev mem_iff ev_gs ev_gm)
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
namespace GlobalTheory.CoverFrameMod
theorem _root_.solution (d : DeltaDat Xo c n) [Algebra c.F ℂ] [Algebra d.c₂.F ℂ] (y : FrPt d.Xo₂ d.c₂ ℂ)
    (y' : FrPt Xo c ℂ) (h : FrOver d y y') :
    ∃ (O : Xo.univ.t.PP.L.ι → d.Xo₂.univ.t.PP.L.ι → d.Xo₂.univ.t.G.left.Opens)
      (ω : ∀ i j, Γ(d.Xo₂.univ.t.G.left, O i j)),
      (∀ i j (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left), ⊤ ≤ p ⁻¹ᵁ O i j ↔
        (⊤ ≤ (p ≫ d.m.φ) ⁻¹ᵁ Xo.univ.t.PP.L.U i ∧ ⊤ ≤ p ⁻¹ᵁ d.Xo₂.univ.t.PP.L.U j)) ∧
      (∀ i j (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left), ⊤ ≤ p ⁻¹ᵁ O i j → valAt' p (O i j) (ω i j) ≠ 0) ∧
      (∀ i j i' j' (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left), ⊤ ≤ p ⁻¹ᵁ O i j → ⊤ ≤ p ⁻¹ᵁ O i' j' →
        valAt' p (O i j) (ω i j) *
            valAt' p (d.Xo₂.univ.t.PP.L.U j ⊓ d.Xo₂.univ.t.PP.L.U j') (d.Xo₂.univ.t.PP.L.g j j').val =
          valAt' (p ≫ d.m.φ) (Xo.univ.t.PP.L.U i ⊓ Xo.univ.t.PP.L.U i') (Xo.univ.t.PP.L.g i i').val *
            valAt' p (O i' j') (ω i' j')) ∧
      (∀ i j (x : Sp ℂ ⟶ d.Xo₂.X) (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left), p = x ≫ eSec d.Xo₂.univ.t.G →
        ⊤ ≤ p ⁻¹ᵁ O i j →
        valAt' (x ≫ d.r) ((Xo.univ.t.PP.L.pull (eSec Xo.univ.t.G)).U (fun _ => i))
            (Xo.univ.t.PP.rig.s (fun _ => i)).val =
          valAt' p (O i j) (ω i j) *
            valAt' x ((d.Xo₂.univ.t.PP.L.pull (eSec d.Xo₂.univ.t.G)).U (fun _ => j))
              (d.Xo₂.univ.t.PP.rig.s (fun _ => j)).val) ∧
      ∀ i j (pt : Sp ℂ ⟶ Gx y.x) (pt' : Sp ℂ ⟶ Gx y'.x) (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left),
        pt ≫ Formalism.L2.PjFree.gxFst y.x = p → pt ≫ Formalism.L2.PjFree.gxSnd y.x = 𝟙 (Sp ℂ) →
        pt' ≫ Formalism.L2.PjFree.gxFst y'.x = p ≫ d.m.φ → pt' ≫ Formalism.L2.PjFree.gxSnd y'.x = 𝟙 (Sp ℂ) →
        ⊤ ≤ p ⁻¹ᵁ O i j →
        valAt' pt' ((PPx y'.x).U (fun _ => i)) (y'.s.f (fun _ => i)) =
          valAt' p (O i j) (ω i j) * valAt' pt ((PPx y.x).U (fun _ => j)) (y.s.f (fun _ => j)) := by
  obtain ⟨-, -, w, pm, ⟨hg, hw⟩, hs, hf, hc⟩ := (FrameLift.frOver_iff d y y').1 h
  have g := (isGen_iff w).1 hg
  have r := (maps_iff w _ (fun _ => eSec Xo.univ.t.G) _ d.Xo₂.univ.t.PP.rig Xo.univ.t.PP.rig d.m.cm.e _
    (rigPull_le d.m.cm.F d.m.cm.e d.m.cm.e_comm Xo.univ.t.PP.L) (fun _ => rfl)).1 hw
  refine ⟨fun i j => (LB.div (Xo.univ.t.PP.L.pull d.m.φ) d.Xo₂.univ.t.PP.L).U ((fun _ => i), j),
    fun i j => (w.s ((fun _ => i), j)).val, fun i j p => ?_, fun i j p hp => ?_, fun i j i' j' p hp hp' => ?_,
    fun i j x p e hp => ?_, fun i j pt pt' p e₁ e₂ e₃ e₄ hp => ?_⟩
  · exact mem_div.trans (and_congr (mem_iff (p ≫ d.m.φ) _) (mem_iff p _))
  · exact val_ne w p (mem_div.1 hp).1 (mem_div.1 hp).2
  · exact val_pgen g p (mem_div.1 hp).1 (mem_div.1 hp).2 (mem_div.1 hp').1 (mem_div.1 hp').2
  · subst e
    have A := val_pmaps d.m.cm.e_comm r x (mem_div.1 hp).1 (mem_div.1 hp).2
    rw [d.m.base] at A
    exact A
  · subst e₁
    obtain rfl : pt' = pt ≫ pm := by
      apply Limits.pullback.hom_ext
      · exact e₄.trans (e₂.symm.trans ((Category.assoc _ _ _).trans (congrArg (pt ≫ ·) hf)).symm)
      · exact e₃.trans ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (pt ≫ ·) hs)).symm)
    exact val_rel hs hc pt (mem_div.1 hp).1 (mem_div.1 hp).2
end GlobalTheory.CoverFrameMod
