-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.group_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:53.538398+00:00
-- url     : https://prove2.me/submissions/fcde1bfd-8c14-4147-891a-f455e524c16a

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_add
import Theorems.hex_c5.hex_f7.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_X
import Theorems.hex_4c.hex_d6.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_sum
import Theorems.hex_93.hex_ad.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_subst
import Theorems.hex_79.hex_72.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_subst
import Theorems.hex_75.hex_65.Thm_P2M_GlobalTheory_RowLaw_GaugeDeriv_subst_sum__96aa04afe1c5
import Theorems.hex_15.hex_6b.Thm_GlobalTheory_RowLaw_GaugeDeriv_ex_lg
import Theorems.hex_5c.hex_2b.Thm_GlobalTheory_RowLaw_GaugeDeriv_exists_sum
import Theorems.hex_15.hex_c6.Thm_GlobalTheory_RowLaw_GaugeDeriv_sum_lie
import Theorems.hex_88.hex_40.Thm_GlobalTheory_RowLaw_GaugeDeriv_sum_fil
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GaugeDeriv
variable {C : Type} [Field C] {V : VF C} {σ τ υ : Type}
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {Y : RawChart C d I κ}
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution (R : RLaw Y V) {g : Fin 2} {H : Y.CartHyp V g} (S : Sys (RawChart.cart H))
    {t : I g → MvPowerSeries (I g) C} (ht : S.IsT t) {Θ : WV I → MvPowerSeries (WV I) C}
    (hΘ0 : ∀ w, constantCoeff (Θ w) = 0) (hΘ : ∀ c, Θ ⟨g, c⟩ = upG g (t c)) :
    ∃ P : κ → MvPowerSeries (WV I) C, (∀ i, constantCoeff (P i) = 0) ∧ (∀ i, IntS V (P i)) ∧
      (∀ i, subst Θ (P i) = Y.expPt g i) ∧
      ∀ q : JJ I g, ∃ J, IntS V J ∧ subst Θ (subst P (Y.sg (Y.u (1 - g) q))) = subst Θ J + upG g (S.ze t q) +
        ∑ y : I g, (if Y.ty g y = Y.ty (1 - g) q then Y.sg1 (Y.u g y) (Y.u (1 - g) q) else 0) •
          (X (⟨g, y⟩ : WV I) : MvPowerSeries (WV I) C) := by
  classical
  have hc : ∀ c, S.cur c ∈ Y.TySet V g := fun c => (S.curve c).1
  choose γ lam hγ hlam h1 h2 using hc
  have hX : ∀ c : I g, ∀ _ : Unit, constantCoeff (X (⟨g, c⟩ : WV I) : MvPowerSeries (WV I) C) = 0 :=
    fun _ _ => constantCoeff_X _
  have hU : ∀ c : I g, constantCoeff (X (⟨g, c⟩ : WV I) : MvPowerSeries (WV I) C) = 0 := fun _ => constantCoeff_X _
  have hsU := hasSubst_of_constantCoeff_zero hU
  have hsΘ := hasSubst_of_constantCoeff_zero hΘ0
  have hst : ∀ c, HasSubst fun _ : Unit => t c := fun c => hasSubst_of_constantCoeff_zero fun _ => ht.1 c
  have hint : ∀ (c : I g) (f : PowerSeries C), (∀ n, V.Ge 0 (PowerSeries.coeff n f)) →
      IntS V (subst (fun _ : Unit => (X (⟨g, c⟩ : WV I) : MvPowerSeries (WV I) C)) f) := by
    intro c f hf
    refine int_subst (hX c) (fun _ => int_X _) fun μ => ?_
    rw [Finsupp.unique_single μ]
    exact hf _
  obtain ⟨P, h0, hi, hl, hs⟩ := exists_sum R Finset.univ
    (fun c i => subst (fun _ : Unit => (X (⟨g, c⟩ : WV I) : MvPowerSeries (WV I) C)) (γ c i))
    (fun c i => constantCoeff_subst_zero (hX c) (hγ c i).1) (fun c i => hint c _ (hγ c i).2)
  have k1 : ∀ (c : I g) (f : PowerSeries C),
      subst Θ (subst (fun _ : Unit => (X (⟨g, c⟩ : WV I) : MvPowerSeries (WV I) C)) f) =
        upG g (subst (fun _ : Unit => t c) f) := by
    intro c f
    rw [subst_subst (hX c) hΘ0, subst_X hsΘ, hΘ, upG, upG, subst_subst (fun _ => ht.1 c) hU]
  have k2 : ∀ (c : I g) (f : MvPowerSeries κ C),
      subst (fun i => subst (fun _ : Unit => (X (⟨g, c⟩ : WV I) : MvPowerSeries (WV I) C)) (γ c i)) f =
        subst (fun _ : Unit => (X (⟨g, c⟩ : WV I) : MvPowerSeries (WV I) C)) (alongCv (γ c) f) :=
    fun c f => (subst_subst (fun i => (hγ c i).1) (hX c) f).symm
  have k3 : ∀ b : I g → C, ∑ c, upG g (subst (fun _ : Unit => t c)
      (∑ y, b y • tyS V.l fun s => S.cur c s (Sum.inl y))) =
      ∑ y, b y • (X (⟨g, y⟩ : WV I) : MvPowerSeries (WV I) C) := by
    intro b
    unfold upG
    rw [← subst_sum' hU]
    have : ∀ c, subst (fun _ : Unit => t c) (∑ y, b y • tyS V.l fun s => S.cur c s (Sum.inl y)) =
        ∑ y, b y • subst (fun _ : Unit => t c) (tyS V.l fun s => S.cur c s (Sum.inl y)) := by
      intro c
      rw [subst_sum' (fun _ => ht.1 c)]
      exact Finset.sum_congr rfl fun y _ => subst_smul (hst c) _ _
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, sum_lie S ht]
    rw [subst_sum' hU]
    exact Finset.sum_congr rfl fun y _ => by rw [subst_smul hsU, subst_X hsU]
  refine ⟨P, h0, hi, fun i => ?_, fun q => ?_⟩
  · rw [← ex_lg R (a := fun i => subst Θ (P i)) (fun i => constantCoeff_subst_zero hΘ0 (h0 i)) i]
    unfold RawChart.expPt
    congr 1
    funext x
    rw [← subst_subst h0 hΘ0, hl, subst_sum' hΘ0]
    simp only [k2, k1, h1, k3]
  · refine ⟨_, int_add (hs _ (R.uint (1 - g) q)) (int_sum (s := Finset.univ) fun c _ => hint c _ (hlam c q).2), ?_⟩
    have h3 : ∀ c, alongCv (γ c) (Y.sg (Y.u (1 - g) q)) = lam c q - (tyS V.l fun s => S.cur c s (Sum.inr q)) +
        ∑ y, (if Y.ty g y = Y.ty (1 - g) q then Y.sg1 (Y.u g y) (Y.u (1 - g) q) else 0) •
          tyS V.l fun s => S.cur c s (Sum.inl y) := by
      intro c
      rw [h2 c q]
      simp only [ite_smul, zero_smul]
      abel
    have h4 : upG g (S.ze t q) = -∑ c, upG g (subst (fun _ : Unit => t c) (tyS V.l fun s => S.cur c s (Sum.inr q))) := by
      unfold upG
      rw [← subst_sum' hU, sum_fil S ht, ← coe_substAlgHom hsU, map_neg, neg_neg]
    have h5 : ∀ c, upG g (subst (fun _ : Unit => t c) (alongCv (γ c) (Y.sg (Y.u (1 - g) q)))) =
        upG g (subst (fun _ : Unit => t c) (lam c q)) -
        upG g (subst (fun _ : Unit => t c) (tyS V.l fun s => S.cur c s (Sum.inr q))) +
        upG g (subst (fun _ : Unit => t c) (∑ y, (if Y.ty g y = Y.ty (1 - g) q then
          Y.sg1 (Y.u g y) (Y.u (1 - g) q) else 0) • tyS V.l fun s => S.cur c s (Sum.inl y))) := by
      intro c
      unfold upG
      rw [h3, subst_add (hst c), subst_sub (hst c), subst_add hsU, subst_sub hsU]
    rw [subst_add hsΘ, subst_sub hsΘ, subst_sum' hΘ0, subst_sum' hΘ0, h4, ← k3]
    simp only [k2, k1, h5, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
end GlobalTheory.RowLaw.GaugeDeriv
