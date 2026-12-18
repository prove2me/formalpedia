-- Prove2me | solution 1 for GlobalTheory.LevStab.lev_stab_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:55:14.300237+00:00
-- url     : https://prove2.me/submissions/0b7e26b2-6f81-47f1-876a-7dd57ced409a

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_28.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatK
import Definitions.hex_39.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlobLatCompanOfLev
import Theorems.hex_9d.hex_ba.Thm_GlobalTheory_LevStab_incl_int_mem
import Theorems.hex_dd.hex_e4.Thm_GlobalTheory_LevStab_int_conj
import Theorems.hex_98.hex_8e.Thm_GlobalTheory_LevStab_globLat_compan_of_lev
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_40.hex_cd.Thm_Formalism_IncomingBounds_LatticeIndexAlt_isLat_sup
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_a0.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_Br_isLat_dlN
import Theorems.hex_e5.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_Comp_isLat_smul
import Theorems.hex_f2.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_Comp_isLat_sup
import Theorems.hex_b3.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_incl_int_mem
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_ac.hex_39.Thm_GlobalTheory_SDCompan_compan_eq
import Theorems.hex_58.hex_d8.Thm_GlobalTheory_SDCompan_compan_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevStab
namespace GlobalTheory.LevStab
theorem _root_.solution : ∀ {D : D7} (i : ℕ) (hi : i ≤ D.R.m) {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
    (lev : StepLevel D.host.F D.host.E (sigD D) (gramN D i hi) T D.R.f bad) (a : 𝓞 D.host.E) (κ : lev.U)
    (B : GL (Fin (D.R.N i)) D.host.E) (Q : HeightOneSpectrum (𝓞 D.host.E)),
    mvL B (stdAt D.host.E (D.R.N i) Q) = Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (compan (sp := D.sp) (gramN D i hi) a lev.Lb) →
    CongAt (F := D.host.F) Q 0 ((ratA D.host.F B)⁻¹ * κ.1 * ratA D.host.F B) ∧
      CongAt (F := D.host.F) Q 0 ((ratA D.host.F B)⁻¹ * κ.1 * ratA D.host.F B)⁻¹ := by
  intro D i hi T bad lev a κ B Q hB
  have hLb : Formalism.L2.GlobalTheoryTheory.Comp.IsLat lev.Lb := ⟨lev.Lb_fin, lev.Lb_span⟩
  have hfix : ∀ g ∈ lev.U, Formalism.UG.CS.globLat g (compan (sp := D.sp) (gramN D i hi) a lev.Lb) =
      compan (sp := D.sp) (gramN D i hi) a lev.Lb := fun g hg => GlobalTheory.LevStab.globLat_compan_of_lev i hi lev a g hg
  have hmem : ∀ g ∈ lev.U, ∀ x ∈ compan (sp := D.sp) (gramN D i hi) a lev.Lb,
      (Units.val g) *ᵥ
        (fun l => Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) (x l)) ∈
        Formalism.L2.Herm.hatL (F := D.host.F) (compan (sp := D.sp) (gramN D i hi) a lev.Lb) := by
    intro g hg x hx
    rw [← hfix g⁻¹ (inv_mem hg)] at hx
    have hx' : (Units.val (g⁻¹)⁻¹) *ᵥ
        (fun l => Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) (x l)) ∈
        Formalism.L2.Herm.hatL (F := D.host.F) (compan (sp := D.sp) (gramN D i hi) a lev.Lb) := hx
    rwa [inv_inv] at hx'
  have hfg : (compan (sp := D.sp) (gramN D i hi) a lev.Lb).FG := by
    by_cases ha : a = 0
    · subst ha
      rw [GlobalTheory.SDCompan.compan_zero (sp := D.sp)]
      exact Module.Finite.iff_fg.1 lev.Lb_fin
    · rw [GlobalTheory.SDCompan.compan_eq (sp := D.sp)]
      exact Module.Finite.iff_fg.1 (Formalism.L2.GlobalTheoryTheory.Comp.isLat_sup hLb
        (Formalism.L2.GlobalTheoryTheory.Comp.isLat_smul (Formalism.L2.GlobalTheoryTheory.Br.isLat_dlN D i hi _ hLb) ha)).1
  have hcong : ∀ g ∈ lev.U, CongAt (F := D.host.F) Q 0 ((ratA D.host.F B)⁻¹ * g * ratA D.host.F B) := by
    intro g hg c d
    obtain ⟨s, hs, h⟩ := GlobalTheory.LevStab.int_conj (F := D.host.F) (E := D.host.E) Q B _ hfg hB g (hmem g hg) c d
    refine ⟨s, hs, ?_⟩
    rw [pow_zero, inv_one, map_one, one_mul, Matrix.sub_apply, mul_sub]
    refine sub_mem h ?_
    rw [Matrix.one_apply]
    split_ifs
    · rw [mul_one]; exact GlobalTheory.LevStab.incl_int_mem s
    · rw [mul_zero]; exact zero_mem _
  refine ⟨hcong κ.1 κ.2, ?_⟩
  have e : ((ratA D.host.F B)⁻¹ * κ.1 * ratA D.host.F B)⁻¹ = (ratA D.host.F B)⁻¹ * κ.1⁻¹ * ratA D.host.F B := by group
  rw [e]
  exact hcong _ (inv_mem κ.2)
end GlobalTheory.LevStab
