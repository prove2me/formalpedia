-- Prove2me | solution 1 for GlobalTheory.LevelHecke.Main.uop_rs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:39:29.500781+00:00
-- url     : https://prove2.me/submissions/e1897c01-6e1f-4397-a174-3b76cd30430a

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_b3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumPairsAboveEqAffineHyperplaneStatement
import Definitions.hex_04.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNormStatement
import Definitions.hex_a3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeUnramifiedUniformizerStatement
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantLocalPairMapAdelicStatement
import Definitions.hex_84.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardLevelMoveIncidenceOfPairsStatement
import Definitions.hex_18.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownwardLevelMoveReachesKernelLatticeStatement
import Definitions.hex_9b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormValuesNearPointSpecStatement
import Definitions.hex_e2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorMemAdelicFormsStatement
import Definitions.hex_e8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardHeckeOperatorCommuteDiamondStatement
import Definitions.hex_e5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorPreservesRationalityStatement
import Definitions.hex_63.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedFormsCommensurableOfUStableInjectiveStatement
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeUOperatorRationalInvertibleRamifiedForms
import Theorems.hex_5a.hex_47.Thm_Formalism_L2_Forms_UpNatTie_upTie
import Theorems.hex_57.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_level_places_not_bad
import Theorems.hex_dc.hex_55.Thm_GlobalTheory_LevelHecke_Main_pair_move
import Theorems.hex_c6.hex_3b.Thm_GlobalTheory_LevelHecke_Main_torsionFree
import Theorems.hex_16.hex_de.Thm_GlobalTheory_LevelHecke_locExt_red
import Theorems.hex_1a.hex_4d.Thm_GlobalTheory_LevelHecke_pc_ok
import Theorems.hex_19.hex_0f.Thm_GlobalTheory_T_adelicForm_values_near_point_spec
import Theorems.hex_47.hex_ba.Thm_GlobalTheory_T_finsum_pairsAbove_eq_affineHyperplane
import Theorems.hex_b6.hex_57.Thm_GlobalTheory_T_levelPrime_unramifiedUniformizer
import Theorems.hex_da.hex_97.Thm_GlobalTheory_T_upwardLevelMove_incidence_of_pairs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 2000000

section
noncomputable section
namespace GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
section Local
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
variable {W : Type} [AddCommGroup W] [Module k W]
end Local
end GlobalTheory.LevelHecke
end
end
section
noncomputable section
namespace GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
section Local
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
variable {W : Type} [AddCommGroup W] [Module k W]
end Local
end GlobalTheory.LevelHecke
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
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.Main
variable {D : D7} {u : D.what₂.Word} (T : Forms0 D u)
variable (v : (D.mem u).A.vT)
  (p : GA (sigD D) (gramN D 0 (Nat.zero_le _)) → Pr (𝓞 D.host.E) (Fin (D.R.N 0) → D.host.E) ((D.mem u).A.Fv v))
  (hp : PMap T.cls0.lev (T.atT.eV v).1 (T.atT.eV v).2 p) (hy : ∀ c, p (T.cls0.y c) = pc T.lv0 v c)
include hp hy
set_option maxHeartbeats 2000000
theorem solution (g) (hg : g ∈ AdFun T.cls0.lev (embT D)) :
    LT.Uop D u 0 v (rs T g) = rs T (upAd (T.atT.res v) (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) (T.atT.eV v).1 p g) := by
  classical
  funext c
  have hun := GlobalTheory.T.levelPrime_unramifiedUniformizer D u T.atT v
  have key : ∀ w : (D.fm u).lv 0 v c, (D.fm u).fv 0 v c w = 1 → ∃ η : GA (sigD D) (gramN D 0 (Nat.zero_le _)),
      AtV (T.atT.eV v).1 η ∧ ((p (T.cls0.y c * η)).Ok (T.atT.res v) ∧ (p (T.cls0.y c * η)).IsKer (pc T.lv0 v c).L ∧
        ∃ e, (p (T.cls0.y c * η)).f e = 1 ∧ locExt (T.atT.res v) (Ld D u 0 (Nat.zero_le _) c) (T.lv0.pr v c)
          ((((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • e) = w) ∧
      (D.fm u).upT 0 v c w (rs T g ((D.fm u).up 0 v c w)) = fun s => g (T.cls0.y c * η) (T.val0.eY s) := by
    intro w hw
    obtain ⟨z, rfl⟩ := T.lv0.pr_surj v c w
    obtain ⟨γ, η, κ, h1, h2, h3, h4, h5, h6⟩ := T.up_natural_level_zero.upTie v c z hw
    refine ⟨η, h1, ?_, h6 g hg⟩
    rw [pair_move hp γ _ _ η κ h2, hy]
    exact ⟨(pc_ok _ _ _).act _, GlobalTheory.T.upwardLevelMove_incidence_of_pairs D u T.atT 0 _ T.lv0 T.cls0 v c _ z γ.1 hw h3 h4 h5⟩
  choose! η h1 h2 h3 using key
  have hsum := GlobalTheory.T.finsum_pairsAbove_eq_affineHyperplane _ _ _ _ _ (T.atT.res v) (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) (pc T.lv0 v c)
    (locExt (T.atT.res v) (Ld D u 0 (Nat.zero_le _) c) (T.lv0.pr v c)) ((D.fm u).fv 0 v c)
    (fun w => p (T.cls0.y c * η w)) (valAt (T.atT.eV v).1 p g (T.cls0.y c)) (T.atT.res_surj v) hun.1 torsionFree
    (pc_ok T.lv0 v c).sat
    (locExt_red _ _ hun _ _ (T.lv0.pr_smul v c) (T.lv0.pr_surj v c) (T.lv0.pr_ker v c)) (fun _ _ => rfl) h2
  have hval := (GlobalTheory.T.adelicForm_values_near_point_spec _ _ _ _ _ _ _ _ _ T.cls0.lev (embT D) _ (T.atT.eV v).2 _ p (level_places_not_bad T.atT v) hp g hg).1
  funext s
  show _ = upAd _ _ _ p g (T.cls0.y c) (T.val0.eY s)
  unfold upAd
  rw [hy, hsum, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_apply]
  simp only [LT.Uop, LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearEquiv.coe_coe]
  refine Finset.sum_congr (by ext w; simp) fun w hw => ?_
  have hw' : (D.fm u).fv 0 v c w = 1 := by simpa using hw
  rw [h3 w hw', hval _ _ (h1 w hw')]
