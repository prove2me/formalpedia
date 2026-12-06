-- Prove2me | solution 1 for GlobalTheory.LevelHecke.Main.uop_inj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:39:42.33546+00:00
-- url     : https://prove2.me/submissions/90eab8b4-05b3-4d1f-bfc8-6418e4e19c39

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
import Theorems.hex_23.hex_c5.Thm_Formalism_L2_Forms_rhoT_eq
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_adelic_function_right_translate_diamond
import Theorems.hex_57.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_level_places_not_bad
import Theorems.hex_91.hex_e0.Thm_GlobalTheory_LevelHecke_Main_exists_dia
import Theorems.hex_50.hex_36.Thm_GlobalTheory_LevelHecke_Main_mem_Fi
import Theorems.hex_dc.hex_55.Thm_GlobalTheory_LevelHecke_Main_pair_move
import Theorems.hex_c6.hex_3b.Thm_GlobalTheory_LevelHecke_Main_torsionFree
import Theorems.hex_ea.hex_b0.Thm_GlobalTheory_LevelHecke_Main_uop_rs
import Theorems.hex_12.hex_da.Thm_GlobalTheory_LevelHecke_Main_zero_of_rs
import Theorems.hex_16.hex_de.Thm_GlobalTheory_LevelHecke_locExt_red
import Theorems.hex_fd.hex_57.Thm_GlobalTheory_LevelHecke_loc_sat
import Theorems.hex_e9.hex_c5.Thm_GlobalTheory_LevelHecke_pc_isKer
import Theorems.hex_1a.hex_4d.Thm_GlobalTheory_LevelHecke_pc_ok
import Theorems.hex_19.hex_0f.Thm_GlobalTheory_T_adelicForm_values_near_point_spec
import Theorems.hex_48.hex_45.Thm_GlobalTheory_T_downwardLevelMove_reaches_kernelLattice
import Theorems.hex_98.hex_4e.Thm_GlobalTheory_T_eq_zero_of_sum_inc_eq_zero_of_sum_dil_eq_zero
import Theorems.hex_b6.hex_57.Thm_GlobalTheory_T_levelPrime_unramifiedUniformizer
import Theorems.hex_8d.hex_5f.Thm_GlobalTheory_T_upwardOperator_mem_adelicForms
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 2000000

section
noncomputable section
namespace Formalism.BasicNotions
open NumberField
end Formalism.BasicNotions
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
theorem solution (φ : LT.Fn D u 0) (hφ : φ ∈ (D.mem u).A.Mram) (h0 : LT.Uop D u 0 v φ = 0) : φ = 0 := by
  classical
  have h1 : φ ∈ (D.fm u).Fi 0 := by rw [(D.fm u).Fi_zero]; exact hφ.1
  have h2 : (D.mem u).A.Nm v φ = 0 := (Submodule.mem_iInf _).1 hφ.2 v
  obtain ⟨g, hg, rfl⟩ := (mem_Fi T φ).1 h1
  have hun := GlobalTheory.T.levelPrime_unramifiedUniformizer D u T.atT v
  have hb := level_places_not_bad T.atT v
  obtain ⟨hv1, hv2, hv3⟩ := GlobalTheory.T.adelicForm_values_near_point_spec _ _ _ _ _ _ _ _ _ T.cls0.lev (embT D) _ (T.atT.eV v).2 _ p hb hp g hg.1
  have hU := GlobalTheory.T.upwardOperator_mem_adelicForms _ _ _ _ _ _ _ _ _ T.cls0.lev (embT D) _ (T.atT.eV v).2 _ p hb hp
    (T.atT.res v) (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) _ g hg
  rw [uop_rs T v p hp hy g hg.1] at h0
  have hU0 := zero_of_rs T _ hU.1 h0
  choose k δ hk hδ using exists_dia T v
  have hN : ∀ x, ∑ a, g (x * δ a) = 0 := by
    intro x
    have hm : (∑ a, fun x => g (x * δ a)) ∈ AdFun T.cls0.lev (embT D) :=
      Submodule.sum_mem _ fun a _ => adelic_function_right_translate_diamond _ _ _ _ hb (hδ a) hg.1
    have := zero_of_rs T _ hm (by
      rw [← h2]
      unfold ColumnsAtT.Nm
      have e : ∀ a, (D.mem u).A.rhoT v a (rs T g) = rs T (fun x => g (x * δ a)) :=
        fun a => rhoT_eq T.val0 v a (k a) (hk a) (δ a) (hδ a) g hg.1
      rw [LinearMap.sum_apply, Finset.sum_congr rfl (fun a _ => e a)]
      funext c s
      simp only [rs, Finset.sum_apply]) x
    rwa [Finset.sum_apply] at this
  funext c
  haveI : Module.Finite ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) :=
    Module.finite_of_finrank_pos (by rw [(D.fm u).lk_rank]; exact D.R.N_pos 0)
  haveI : Finite ((D.fm u).lk 0 v c) := Module.finite_of_finite ((D.mem u).A.Fv v)
  have hinj := GlobalTheory.T.eq_zero_of_sum_inc_eq_zero_of_sum_dil_eq_zero _ _ _ _ _ (T.atT.res v) (((D.mem u).A.T : ℕ) : 𝓞 D.host.E)
    (loc (T.atT.res v) (Lk T.atT 0 (Nat.zero_le _) v c))
    (locExt (T.atT.res v) (Lk T.atT 0 (Nat.zero_le _) v c) (T.lv0.prk v c)) (valAt (T.atT.eV v).1 p g (T.cls0.y c))
    (T.atT.res_surj v) hun.1 torsionFree (loc_sat _ _)
    (locExt_red _ _ hun _ _ (T.lv0.prk_smul v c) (T.lv0.prk_surj v c) (T.lv0.prk_ker v c))
    (fun g' hg' => by
      obtain ⟨γ, η, κ, e1, e2, e3, e4, -⟩ := T.down_natural_level_zero v c g' hg'
      obtain ⟨f1, f2⟩ := GlobalTheory.T.downwardLevelMove_reaches_kernelLattice D u T.atT 0 _ T.lv0 T.cls0 v c _ g' γ.1 e3 e4
      have hm := pair_move hp γ _ _ η κ e2
      rw [hy] at hm
      refine ⟨_, f1, f2, ?_⟩
      have := hU0 (T.cls0.y c * η)
      unfold upAd at this
      rwa [hm, hv2 _ _ e1] at this)
    (fun q _ _ => by
      have e : ∀ a : ((D.mem u).A.Fv v)ˣ, valAt (T.atT.eV v).1 p g (T.cls0.y c) (q.dil (a : (D.mem u).A.Fv v)) =
          valAt (T.atT.eV v).1 p (fun y => g (y * δ a)) (T.cls0.y c) q := fun a => by
        rw [← hk a]; exact hv3 (k a) (δ a) _ q (by rw [hk a]; exact a.ne_zero) (hδ a)
      rw [Finset.sum_congr rfl (fun a _ => e a)]
      unfold valAt
      split_ifs with h
      · exact hN _
      · simp)
    (pc T.lv0 v c) (pc_ok _ _ _) (pc_isKer T.lv0 T.cls0 v c)
  have h3 := hv1 (T.cls0.y c) 1 (fun v' _ => map_one _)
  rw [mul_one, hy, hinj] at h3
  funext s
  show g _ _ = 0
  rw [← h3]; rfl
