-- Prove2me | solution 1 for GlobalTheory.SymLiftMul.symLift_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:34:10.395832+00:00
-- url     : https://prove2.me/submissions/3520bc37-a959-4e05-a792-3d4b57c3e415

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOdd
import Theorems.hex_eb.hex_9c.Thm_GlobalTheory_SymLiftMul_sq_factor
import Theorems.hex_f7.hex_15.Thm_GlobalTheory_SymLiftMul_pow_factor
import Theorems.hex_0e.hex_cf.Thm_GlobalTheory_SymLiftMul_lift_translT
import Theorems.hex_da.hex_8c.Thm_GlobalTheory_SymLiftMul_lift_fst_left
import Theorems.hex_e0.hex_80.Thm_GlobalTheory_SymLiftMul_pow_val
import Theorems.hex_c3.hex_6b.Thm_P2M_GlobalTheory_SymLiftMul_sym_val__e49454703f67
import Theorems.hex_a8.hex_50.Thm_GlobalTheory_SymLiftMul_tval_periodic
import Theorems.hex_71.hex_16.Thm_GlobalTheory_CommPairing_commIsOf_iff
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_CommutatorPairing_commIsOf_iff
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_b5.hex_b0.Thm_GlobalTheory_CommutatorPairing_lift_translT
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_GlobalLift_weilIs_iff_commIsOf
import Theorems.hex_1b.hex_5b.Thm_GlobalTheory_ThetaAct_exists_act
import Theorems.hex_01.hex_26.Thm_GlobalTheory_ThetaAct_exists_mul
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_d3.hex_28.Thm_GlobalTheory_ThetaAct_isActOf_iff
import Theorems.hex_e4.hex_bb.Thm_GlobalTheory_ThetaAct_sv_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_80.hex_69.Thm_GlobalTheory_ThetaAct_translT_translT
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymLiftMul
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}
namespace GlobalTheory.SymLiftMul
theorem _root_.solution [IsCommMonObj A] (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {n : ℕ} (hn : Odd n)
    {a b : T ⟶ A} {Ua Ub Uab : ThetaGrp A L k T} {e : Γ(T.left, ⊤)ˣ} (ha : SymLift A L k n a Ua)
    (hb : SymLift A L k n b Ub) (hab : SymLift A L k n (a * b) Uab) (he : WeilIs A L k a b e) :
    ∃ r : Γ(T.left, ⊤)ˣ, r ^ 2 = e ∧ r ^ n = 1 ∧ ∀ s s₁ s₂ s₃ : LB.Sec (LPow A L k T), IsActOf A L k Ub s s₁ →
      IsActOf A L k Ua s₁ s₂ → IsActOf A L k Uab s s₃ → ∀ j, s₂.f j = liftFun A _ (r : Γ(T.left, ⊤)) * s₃.f j := by
  have t1 : ∀ (c : Γ(T.left, ⊤)) (s : (LPow A L k T).Sec) (j : (LPow A L k T).ι),
      (SecM.toSec A (c • SecM.ofSec A s)).f j = liftFun A _ c * s.f j := fun c s j => rfl
  obtain ⟨Θ, hΘpt, hΘ⟩ := GlobalTheory.ThetaAct.exists_mul hL Ua Ub
  have hpts : Uab.pt = Θ.pt := by rw [hΘpt, hab.pt_eq, ha.pt_eq, hb.pt_eq, mul_comm]
  obtain ⟨c, hc⟩ := GlobalTheory.ThetaAct.exists_ratio hG hA hL Uab Θ hpts
  have key : ∀ p : T.left, (gm (𝟙 T.left) p ⊤ c) ^ 2 = gm (𝟙 T.left) p ⊤ e ∧ (gm (𝟙 T.left) p ⊤ c) ^ n = 1 := by
    intro p
    obtain ⟨J, hJ, -⟩ := exists_good L hL p (K := Empty) Empty.elim Empty.elim (fun a => a.elim) (fun a => a.elim)
    have hfst : ∀ y : T ⟶ A, (lift (𝟙 T) y).left ≫ (fst T A).left = 𝟙 T.left := fun y => by
      rw [lift_fst_left, Over.id_left]
    have hm : ∀ y, tval Ua (lift (𝟙 T) y).left p J * tval Ub (lift (𝟙 T) (a * y)).left p J =
        gm (𝟙 T.left) p ⊤ c * tval Uab (lift (𝟙 T) y).left p J := fun y => by
      have h1 := hΘ _ (lift (𝟙 T) y).left p J hJ
      have h2 := hc _ (lift (𝟙 T) y).left p J hJ
      rw [lift_translT, Category.id_comp, ha.pt_eq] at h1
      rw [hfst, gs_unit _ p ⊤ trivial c] at h2
      rw [← h1]
      exact Units.ext (by rw [Units.val_mul]; exact h2)
    have hC : CommIsOf A L k Ua Ub e :=
      (GlobalTheory.GlobalLift.weilIs_iff_commIsOf hG hA hL Ua Ub e).mp (by rw [ha.pt_eq, hb.pt_eq]; exact he)
    have hcomm : ∀ y, tval Ua (lift (𝟙 T) y).left p J * tval Ub (lift (𝟙 T) (a * y)).left p J =
        tval Ub (lift (𝟙 T) y).left p J * tval Ua (lift (𝟙 T) (b * y)).left p J * gm (𝟙 T.left) p ⊤ e :=
      fun y => by
        have h1 := (GlobalTheory.CommPairing.commIsOf_iff hL Ua Ub e).mp hC _ (lift (𝟙 T) y).left p J hJ
        rw [lift_translT, lift_translT, Category.id_comp, Category.id_comp, ha.pt_eq, hb.pt_eq, hfst] at h1
        exact h1
    obtain ⟨nu, hnu, -⟩ := ha.sym
    have sa := fun y => sym_val' hG hA hL ha hnu (𝟙 T) hJ y
    have sb := fun y => sym_val' hG hA hL hb hnu (𝟙 T) hJ y
    have sc := fun y => sym_val' hG hA hL hab hnu (𝟙 T) hJ y
    simp only [Category.id_comp] at sa sb sc
    have hsq := sq_factor (fa := fun y => tval Ua (lift (𝟙 T) y).left p J)
      (fb := fun y => tval Ub (lift (𝟙 T) y).left p J) (fc := fun y => tval Uab (lift (𝟙 T) y).left p J)
      (ν := fun y => nval nu (lift (𝟙 T) y).left p J) (a := a) (b := b) hm hcomm sa sb sc
    refine ⟨hsq, ?_⟩
    have hcomm2 : ∀ y, tval Ua (lift (𝟙 T) y).left p J * tval Ub (lift (𝟙 T) (a * y)).left p J =
        tval Ub (lift (𝟙 T) y).left p J * tval Ua (lift (𝟙 T) (b * y)).left p J * gm (𝟙 T.left) p ⊤ c ^ 2 :=
      fun y => by rw [hsq]; exact hcomm y
    have pa := fun y => pow_val ha.pow_eq (𝟙 T) hJ y
    have pb := fun y => pow_val hb.pow_eq (𝟙 T) hJ y
    have pc := fun y => pow_val hab.pow_eq (𝟙 T) hJ y
    have hp := tval_periodic hG hA hL hb.pow_eq Ua (𝟙 T) hJ
    simp only [Category.id_comp, ha.pt_eq, hb.pt_eq, hab.pt_eq] at pa pb pc hp
    exact pow_factor (fa := fun y => tval Ua (lift (𝟙 T) y).left p J)
      (fb := fun y => tval Ub (lift (𝟙 T) y).left p J) (fc := fun y => tval Uab (lift (𝟙 T) y).left p J)
      (a := a) (b := b) hn hm hcomm2 pa pb pc hp
  refine ⟨c, unit_ext fun p _ => by rw [map_pow]; exact (key p).1,
    unit_ext fun p _ => by rw [map_pow, map_one]; exact (key p).2, ?_⟩
  intro s s₁ s₂ s₃ h1 h2 h3 j
  obtain ⟨w1, hw1⟩ := GlobalTheory.ThetaAct.exists_act hL Ub (SecM.ofSec A s)
  obtain ⟨w2, hw2⟩ := GlobalTheory.ThetaAct.exists_act hL Ua w1
  obtain ⟨w3, hw3⟩ := GlobalTheory.ThetaAct.exists_act hL Uab (SecM.ofSec A s)
  have e1 : SecM.ofSec A s₁ = w1 := GlobalTheory.ThetaAct.sv_ext hL fun y J hy => by
    rw [(GlobalTheory.ThetaAct.isActOf_iff hL Ub s s₁).mp h1 y J hy, hw1 _ (𝟙 _) y J hy]
  have e2 : SecM.ofSec A s₂ = w2 := GlobalTheory.ThetaAct.sv_ext hL fun y J hy => by
    rw [(GlobalTheory.ThetaAct.isActOf_iff hL Ua s₁ s₂).mp h2 y J hy, e1, hw2 _ (𝟙 _) y J hy]
  have e3 : SecM.ofSec A s₃ = w3 := GlobalTheory.ThetaAct.sv_ext hL fun y J hy => by
    rw [(GlobalTheory.ThetaAct.isActOf_iff hL Uab s s₃).mp h3 y J hy, hw3 _ (𝟙 _) y J hy]
  have hkey : w2 = (c : Γ(T.left, ⊤)) • w3 := GlobalTheory.ThetaAct.sv_ext hL fun y J hy => by
    rw [hw2 _ (𝟙 _) y J hy, hw1 _ _ y J hy, GlobalTheory.ThetaAct.sv_smul _ _ _ y hy, hw3 _ (𝟙 _) y J hy]
    have hθ := hΘ _ (𝟙 _) y J hy
    have hr := hc _ (𝟙 _) y J hy
    rw [hθ, Units.val_mul] at hr
    have htr : (𝟙 _ ≫ (translT A Ua.pt).left) ≫ (translT A Ub.pt).left = 𝟙 _ ≫ (translT A Uab.pt).left := by
      rw [Category.assoc, GlobalTheory.ThetaAct.translT_translT, ← hΘpt, ← hpts]
    rw [htr, ← _root_.mul_assoc, hr, _root_.mul_assoc]
  have fin : SecM.ofSec A s₂ = (c : Γ(T.left, ⊤)) • SecM.ofSec A s₃ := by rw [e2, hkey, e3]
  exact (congrArg (fun v => (SecM.toSec A v).f j) fin).trans (t1 _ _ _)
end GlobalTheory.SymLiftMul
