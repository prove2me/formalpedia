-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.allStart_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:01:35.861148+00:00
-- url     : https://prove2.me/submissions/991c4705-c4d8-4270-8f0c-2cbf1521d7eb

import Definitions.hex_e4.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllSet
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_51.hex_36.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieProj
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Theorems.hex_29.hex_9c.Thm_Formalism_L2_FormalSeriesBounds_AllStart_linAct_sum
import Theorems.hex_2a.hex_89.Thm_Formalism_L2_FormalSeriesBounds_AllStart_coeff_one_subst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_82.hex_23.Thm_Formalism_L2_FormalSeriesBounds_OActLog_log_endo
import Theorems.hex_57.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_subst
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_8a.hex_68.Thm_Formalism_L2_FormalSeriesBounds_eval_single_eq_subst
import Theorems.hex_df.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_subst_singlePointUncurry
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd d : ℕ}
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) (p : PairData Y d I) (hP : ProjSt Y p) (g : Fin 2) (w : I g → C)
    (hw : ∀ c, V.Ge 0 (w c)) : ∃ L ∈ (Y.raw p).AllSet V g, ∀ c, L 1 (Sum.inl c) = w c := by
  obtain ⟨e, heI, he0, hhom, -, -, hfix, hspan, -⟩ := hP
  let v : Fin dd → C := ∑ c, w c • p.u g c
  have hvI : ∀ j, V.Ge 0 (v j) := fun j => by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact VF.Ge.sum fun c _ => (hw c).mul_int (p.u_int g c j)
  let P : Fin 1 × Fin dd → PowerSeries C := fun q =>
    MvPowerSeries.C (v q.2) * MvPowerSeries.X ()
  have hP0 : ∀ q, MvPowerSeries.constantCoeff (P q) = 0 := fun q => by
    simp [P]
  have hPI : ∀ q, IntS V (P q) := fun q μ => by
    simp only [P, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    split_ifs
    · rw [mul_one]; exact hvI q.2
    · rw [mul_zero]; exact VF.Ge.zero 0
  have hPS := MvPowerSeries.hasSubst_of_constantCoeff_zero hP0
  let a : ℕ → Fin dd → C := fun n j => PowerSeries.coeff n (MvPowerSeries.subst P (Y.lg j))
  have ha1 : ∀ j, a 1 j = v j := fun j => by
    show MvPowerSeries.coeff (Finsupp.single () 1) (MvPowerSeries.subst P (Y.lg j)) = v j
    have e1 : Y.lg j = MvPowerSeries.X ((0 : Fin 1), j) + (Y.lg j - MvPowerSeries.X ((0 : Fin 1), j)) := by ring
    have h0 := AllStart.coeff_one_subst (Y.lg j - MvPowerSeries.X ((0 : Fin 1), j))
      (fun μ hμ => by rw [map_sub, Y.lg_lin j μ hμ, sub_self]) P hP0
    rw [e1, MvPowerSeries.subst_add hPS, MvPowerSeries.subst_X hPS, map_add, h0, add_zero]
    simp [P, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  have hv : linAct (e g) v = v := by
    show linAct (e g) (∑ c, w c • p.u g c) = ∑ c, w c • p.u g c
    rw [AllStart.linAct_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [hfix g c]
  let b : ℕ → I g → C := fun n => Classical.choose (hspan g (a n))
  have hb : ∀ n, linAct (e g) (a n) = ∑ c, b n c • p.u g c := fun n => Classical.choose_spec (hspan g (a n))
  let Linl : ℕ → I g → C := fun n c => if n = 1 then w c else b n c
  have hkey : ∀ n i, ∑ j, OActLog.linM (e g) i j * a n j = ∑ c, p.u g c i * Linl n c := by
    intro n i
    have hl : ∑ j, OActLog.linM (e g) i j * a n j = linAct (e g) (a n) i := rfl
    rw [hl]
    by_cases hn : n = 1
    · subst hn
      have e2 : a 1 = v := funext ha1
      rw [e2, hv]
      simp only [Linl, if_pos rfl, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · rw [hb n]
      simp only [Linl, if_neg hn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  let γ : Fin dd → PowerSeries C := fun i => MvPowerSeries.subst P (e g i)
  have hγ0 : ∀ i, MvPowerSeries.constantCoeff (γ i) = 0 := fun i => constantCoeff_subst_zero hP0 (he0 g i)
  have hγ : IsCv V γ := fun i => ⟨hγ0 i, fun n => IntS.subst hP0 hPI (heI g i) (Finsupp.single () n)⟩
  have heS : MvPowerSeries.HasSubst (fun q : Fin 1 × Fin dd => e g q.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun q => he0 g q.2
  have hlog : ∀ i, alongCv γ ((Y.raw p).lg i) = ∑ c, (Y.raw p).u g c i • PowerSeries.mk (fun n => Linl n c) := by
    intro i
    have h1 : alongCv γ ((Y.raw p).lg i) = MvPowerSeries.subst P (comp1 Y.lg (e g) i) := by
      show MvPowerSeries.subst γ (un1 (Y.lg i)) = _
      rw [subst_singlePointUncurry hγ0]
      show MvPowerSeries.subst (fun q : Fin 1 × Fin dd => MvPowerSeries.subst P (e g q.2)) (Y.lg i) =
        MvPowerSeries.subst P (ev ![e g] (Y.lg i))
      rw [eval_single_eq_subst, MvPowerSeries.subst_comp_subst_apply heS hPS]
    rw [h1, OActLog.log_endo Y.B.G Y.lg Y.lg_lin Y.lg_add (e g) (he0 g) (hhom g) i]
    simp only [← MvPowerSeries.smul_eq_C_mul]
    rw [← MvPowerSeries.coe_substAlgHom hPS, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom hPS]
    refine PowerSeries.ext fun n => ?_
    simp only [map_sum, map_smul, smul_eq_mul, PowerSeries.coeff_mk]
    exact hkey n i
  let RHS : JJ I g → PowerSeries C := fun q =>
    (0 : PowerSeries C) - alongCv γ ((Y.raw p).sg ((Y.raw p).u (1 - g) q)) +
      ∑ c : I g, if (Y.raw p).ty g c = (Y.raw p).ty (1 - g) q then
        (Y.raw p).sg1 ((Y.raw p).u g c) ((Y.raw p).u (1 - g) q) • PowerSeries.mk (fun n => Linl n c) else 0
  let L : ℕ → I g ⊕ JJ I g → C := fun n k => Sum.elim (fun c => Linl n c) (fun q => PowerSeries.coeff n (RHS q)) k
  refine ⟨L, ⟨γ, fun _ => 0, hγ, fun q => ⟨by simp, fun n => by simpa using VF.Ge.zero (V := V) 0⟩, hlog, ?_⟩, ?_⟩
  · intro q
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk]
    rfl
  · intro c
    show (if 1 = 1 then w c else b 1 c) = w c
    rw [if_pos rfl]
end Formalism.L2.FormalSeriesBounds
