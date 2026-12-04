-- Prove2me | solution 1 for GlobalTheory.UU.ExpExt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:39:13.200245+00:00
-- url     : https://prove2.me/submissions/309c2e33-a1cf-42bd-9953-e057f44d7a52

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsAffineHomOfIsPullbackSpecMap
import Definitions.hex_e6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullSecSval
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalSecComb
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFOfExpT
import Definitions.hex_5b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpansionSectionLineBundlePowerStatement
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Theorems.hex_8c.hex_19.Thm_GlobalTheory_UU_ExpExt_sec_decomp
import Theorems.hex_84.hex_bc.Thm_GlobalTheory_UU_ExpExt_gs_scal
import Theorems.hex_1b.hex_e4.Thm_GlobalTheory_LevelExpansion_sval_comp
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e5.hex_72.Thm_GlobalTheory_T_exists_expansion_section_lineBundle_power
import Theorems.hex_1c.hex_3c.Thm_GlobalTheory_UU_ExpLin_sum_comb
import Theorems.hex_c4.hex_a9.Thm_GlobalTheory_UU_ExpLin_sval_secComb
import Theorems.hex_47.hex_f5.Thm_GlobalTheory_UU_IntExp_sval_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_76.hex_97.Thm_GlobalTheory_UU_exists_pullSec_sval
import Theorems.hex_af.hex_0a.Thm_P2M_GlobalTheory_UU_whisker_fam_T_e5d72d444ec4
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ExpExt
namespace GlobalTheory.UU.ExpExt
theorem _root_.solution : Laws → Laws2 → (AllPre fun {V} _ _ _ {_} {_} {_} _ _ U => ∀ (W : Type) [CommRing W] [IsLocalRing W] [Algebra V W], FinExt V W → ∀ k, 1 ≤ k → ∀ σ, ∃ f, U.ExpT (TA V W) k σ f ∧ ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (φ : TF (R := V) F ⟶ TA V W) t s, U.PullG F φ k σ t → PullB _ F φ k f s → U.ExpF F k t s) := by
  classical
  intro hL hL2 V _ _ _ hV D A G _ _ U W _ _ _ hW k hk σ
  have := hW.1
  have := hW.2.1
  let b := Module.finBasis V W
  obtain ⟨τ, hτ⟩ := sec_decomp b (p := G.hom) (q := (fst (TA V W) G).left) (π := (snd (TA V W) G).left)
    (IsPullback.of_hasPullback (TA V W).hom G.hom).flip (fun _ : Fin 1 => 𝟙 G.left) (fun _ => Category.comp_id _) σ
  choose σ' hσ' using fun i => exists_pullSec_sval (τ i) (snd (𝟙_ _) G).left (fun _ => (snd (𝟙_ _) G).left)
    (fun _ => Category.comp_id _)
  have hσ : ∀ (Z : Scheme.{0}) (r : Z ⟶ (TA V W ⊗ G).left) (r' : Z ⟶ (𝟙_ _ ⊗ G).left) (z : Z) (J),
      Good U.P.L.L z J → r' ≫ (snd _ G).left = r ≫ (snd _ G).left →
      sval σ r z J = ∑ i, gs (r ≫ (fst (TA V W) G).left) z ⊤ (cst (b i)) * sval (σ' i) r' z J :=
    fun Z r r' z J hJ h => (hτ Z r z J hJ).trans (Finset.sum_congr rfl fun i _ => by rw [hσ' i Z r' z J hJ, h])
  choose g hg using fun i => GlobalTheory.T.exists_expansion_section_lineBundle_power hL hL2 V hV D A G U k hk (σ' i)
  choose g' hg' using fun i α => exists_pullSec_sval (g i α) (toUnit (TA V W) ▷ D.P.A).left (famφT D (TA V W) α)
    (whisker_famφT D _ α)
  have s1 : ∀ (T B : Over (Spec (CommRingCat.of V))), (toUnit T ▷ B).left ≫ (snd (𝟙_ _) B).left = (snd T B).left :=
    fun T B => congrArg CommaMorphism.left (whiskerRight_snd (toUnit T) B)
  have s2 : ∀ {T T' : Over (Spec (CommRingCat.of V))} (ρ : T' ⟶ T) (B : Over (Spec (CommRingCat.of V))),
      (ρ ▷ B).left ≫ (fst T B).left = (fst T' B).left ≫ ρ.left := fun ρ B =>
    congrArg CommaMorphism.left (whiskerRight_fst ρ B)
  let f : ∀ α, SecBT D (TA V W) k α := fun α =>
    ExpLin.secComb (fun i => (fst (TA V W) D.P.A).left.appTop.hom (cst (b i))) (fun i => g' i α)
  have hf : ∀ α (Z : Scheme.{0}) (r : Z ⟶ (TA V W ⊗ D.P.A).left) (z : Z) (J), Good D.P.L z J →
      sval (f α) r z J = ∑ i, gs (r ≫ (fst (TA V W) D.P.A).left) z ⊤ (cst (b i)) *
        sval (g i α) (r ≫ (toUnit (TA V W) ▷ D.P.A).left) z J := fun α Z r z J hJ =>
    (ExpLin.sval_secComb (fst (TA V W) D.P.A).left (fun i => cst (b i)) (fun i => g' i α) r z hJ).trans
      (Finset.sum_congr rfl fun i _ => congrArg _ (hg' i α Z r z J hJ))
  refine ⟨f, fun e => ?_, fun F _ _ φ t s hG hB => ?_⟩
  · choose s hs using fun i => hg i e
    refine ⟨Finset.univ.biUnion s, fun Z x rG rB h₁ h₂ h₃ z JG J hG hJ => ?_⟩
    have H := fun i => hs i Z x (rG ≫ (toUnit (TA V W) ▷ G).left) (rB ≫ (toUnit (TA V W) ▷ D.P.A).left)
      (by rw [Category.assoc, s1, h₁]) (by rw [Category.assoc, s1, h₂])
      (by rw [Category.assoc, s2, Category.assoc, s2, ← Category.assoc, h₃, Category.assoc]) z JG J hG hJ
    refine ⟨fun α hα => ?_, ?_⟩
    · rw [hf α Z rB z J hJ]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(H i).1 α (fun hi => hα (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩)), mul_zero]
    · rw [hσ Z rG (rG ≫ (toUnit (TA V W) ▷ G).left) z JG hG (by rw [Category.assoc, s1])]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun α _ => (congrArg (· * _) (hf α Z rB z J hJ)).symm)
      rw [h₃]
      exact ExpLin.sum_comb _ _ _ s (fun i α => sval (g i α) (rB ≫ (toUnit (TA V W) ▷ D.P.A).left) z J) _
        (fun i => (H i).1) (fun i => (H i).2)
  · refine ⟨_, fun i => (Scheme.ΓSpecIso (.of F)).hom.hom (φ.left.appTop.hom (cst (b i))), σ', g, hg, ?_, ?_⟩
    · intro Z rA y rG h₁ h₂ z JA JG hJA hJG
      have e₂ : φ.left ≫ (TA V W).hom = jFK (R := V) F ≫ jK V := Over.w φ
      have e₃ : (fst (TFK (R := V) F) A.A).left ≫ jFK (R := V) F = (snd (TFK (R := V) F) A.A).left ≫ A.A.hom :=
        (Over.w (fst (TFK (R := V) F) A.A)).trans (Over.w (snd (TFK (R := V) F) A.A)).symm
      have e₄ : U.gen.hom.left ≫ A.A.hom = pullback.snd G.hom (jK V) := Over.w U.gen.hom
      have w : (rA ≫ (fst (TFK (R := V) F) A.A).left ≫ φ.left) ≫ (TA V W).hom =
          (y ≫ pullback.fst G.hom (jK V)) ≫ G.hom := (calc
        (y ≫ pullback.fst G.hom (jK V)) ≫ G.hom = y ≫ pullback.fst G.hom (jK V) ≫ G.hom := Category.assoc _ _ _
        _ = y ≫ (U.gen.hom.left ≫ A.A.hom) ≫ jK V := by rw [e₄]; exact congrArg (y ≫ ·) pullback.condition
        _ = (rA ≫ (snd (TFK (R := V) F) A.A).left) ≫ A.A.hom ≫ jK V := by rw [h₁]; simp only [Category.assoc]
        _ = rA ≫ ((fst (TFK (R := V) F) A.A).left ≫ jFK (R := V) F) ≫ jK V := by rw [e₃]; simp only [Category.assoc]
        _ = rA ≫ (fst (TFK (R := V) F) A.A).left ≫ φ.left ≫ (TA V W).hom := by
          rw [e₂]; exact congrArg (rA ≫ ·) (Category.assoc _ _ _)
        _ = _ := (congrArg (rA ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).symm
      let r : Z ⟶ (TA V W ⊗ G).left := pullback.lift _ _ w
      have r₁ : r ≫ (fst (TA V W) G).left = rA ≫ (fst (TFK (R := V) F) A.A).left ≫ φ.left := pullback.lift_fst _ _ _
      have r₂ : r ≫ (snd (TA V W) G).left = y ≫ pullback.fst G.hom (jK V) := pullback.lift_snd _ _ _
      refine (hG Z rA y r h₁ r₂ r₁ z JA JG hJA hJG).trans ((hσ Z r rG z JG hJG (h₂.trans r₂.symm)).trans ?_)
      refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
      rw [r₁]
      exact (gs_scal rA z (fst (TFK (R := V) F) A.A).left φ.left (b i)).symm
    · intro α Z rF rB h z J hJ
      have e : rB = (rF ≫ (φ ▷ D.P.A).left) ≫ (toUnit (TA V W) ▷ D.P.A).left := by
        have w : (φ ▷ D.P.A).left ≫ (snd _ D.P.A).left = (snd _ D.P.A).left :=
          congrArg CommaMorphism.left (whiskerRight_snd φ D.P.A)
        have i : IsIso (snd (𝟙_ (Over (Spec (CommRingCat.of V)))) D.P.A).left := by
          rw [← leftUnitor_hom]; exact inferInstanceAs (IsIso ((Over.forget _).map (λ_ D.P.A).hom))
        rw [← cancel_mono (snd (𝟙_ (Over (Spec (CommRingCat.of V)))) D.P.A).left, Category.assoc, s1,
          Category.assoc, w, h]
      have e' : sval (s α) rF z J = sval (f α) (rF ≫ (φ ▷ D.P.A).left) z J := by
        rw [IntExp.sval_comp (f α) _ rF z J hJ, ← hB α (rF z) _ (fun ψ => hJ (rF ≫ ψ)),
          ← IntExp.sval_comp (s α) _ rF z J hJ, Category.comp_id]
      rw [e', hf α Z _ z J hJ, e]
      refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
      rw [Category.assoc, s2]
      exact (gs_scal rF z (fst (TF (R := V) F) D.P.A).left φ.left (b i)).symm
end GlobalTheory.UU.ExpExt
