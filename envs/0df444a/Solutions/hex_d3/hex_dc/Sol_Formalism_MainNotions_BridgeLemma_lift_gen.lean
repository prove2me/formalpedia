-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lift_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:43.527442+00:00
-- url     : https://prove2.me/submissions/4ee24172-040d-4934-97fd-19b63220d4f8

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
import Definitions.hex_97.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LTheta
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
import Definitions.hex_d9.hex_9c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LisoSmulMem
import Definitions.hex_e0.hex_2a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LFrame
import Definitions.hex_5f.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLift
import Theorems.hex_76.hex_85.Thm_Formalism_MainNotions_BridgeLemma_lift_sep
import Theorems.hex_21.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_lift_adj_symm
import Theorems.hex_88.hex_f5.Thm_Formalism_MainNotions_BridgeLemma_lift_exists_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T : E}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hA : IntegralAdjointUnimodular) (hI : IsotropicIntegralRetraction) (hF : UnitriangularFrameIntegral) (hcm : Formalism.HermitianLatticesTheory.IsCMUnram E)
    (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F F' : LFlag S r T) (hlat : Submodule.IsLattice E Λ)
    (huni : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (hconv : IsFixedConv Λ g F) (hconv' : IsFixedConv Λ g F')
    (he : ∀ a, F'.fl.e a - F.fl.e a ∈ Xflag F a.val) :
    ∃ n ∈ NLam Λ F, ∀ a, n (F.fl.e a) = F'.fl.e a := by

  have hXiso : ∀ x ∈ Xsp F, ∀ y ∈ Xsp F, S.hT x y = 0 := by
    have h1 : ∀ a, ∀ y ∈ Xsp F, S.hT (F.fl.e a) y = 0 := by
      intro a y hy
      replace hy : y ∈ Submodule.span E (Set.range F.fl.e) := hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, rfl⟩ := hz
        exact F.fl.e_iso a b
      | zero => simp
      | add z z' _ _ hz hz' => rw [map_add, hz, hz', add_zero]
      | smul c z _ hz => rw [map_smul, hz, smul_zero]
    intro x hx y hy
    replace hx : x ∈ Submodule.span E (Set.range F.fl.e) := hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      exact h1 a y hy
    | zero => simp
    | add z z' _ _ hz hz' => rw [map_add, LinearMap.add_apply, hz, hz', add_zero]
    | smul c z _ hz => rw [map_smulₛₗ, LinearMap.smul_apply, hz, smul_zero]
  have hXa_le : ∀ j, Xflag F j ≤ Xsp F := fun j => Submodule.span_mono (Set.image_subset_range _ _)
  have hX_le : Xsp F ≤ Xflag F r :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, i.isLt, rfl⟩)
  have hXa_mono : ∀ {i j : ℕ}, i ≤ j → Xflag F i ≤ Xflag F j := fun hij =>
    Submodule.span_mono (Set.image_mono fun a (ha : a.1 < _) => lt_of_lt_of_le ha hij)
  have hXa0 : Xflag F 0 = ⊥ := by
    show Submodule.span E (F.fl.e '' {i | i.1 < 0}) = ⊥
    simp

  obtain ⟨U0, hU0⟩ := lift_exists_map F.fl.e F'.fl.e F.fl.e_indep
  have hU0X : ∀ j, ∀ x ∈ Xflag F j, U0 x - x ∈ Xflag F (j - 1) := by
    intro j x hx
    replace hx : x ∈ Submodule.span E (F.fl.e '' {i | i.1 < j}) := hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      rw [hU0]
      exact hXa_mono (by have : i.1 < j := hi; omega) (he i)
    | zero => simp
    | add z z' _ _ hz hz' =>
      rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hz hz'
    | smul c z _ hz =>
      rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ c hz
  have hFU : ∀ x ∈ Λ, x ∈ Xsp F → U0 x ∈ Λ := hF E S r T Λ g F F' hconv hconv' he U0 hU0
  obtain ⟨P, P', hPP', hPX, hPr, hPi, hP'i, hP'iso⟩ := hI E S Λ (Xsp F) hcm hlat huni hXiso

  obtain ⟨N0, hN0⟩ : ∃ N0 : Module.End E S.V, N0 = (U0 - 1) * P := ⟨_, rfl⟩
  have hN0apply : ∀ x, N0 x = U0 (P x) - P x := fun x => by
    rw [hN0, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
  have hN0X : ∀ x, N0 x ∈ Xsp F := fun x => by
    rw [hN0apply]
    exact hXa_le _ (hU0X r (P x) (hX_le (hPr x)))
  have hN0int : LInt Λ N0 := fun l hl => by
    rw [hN0apply]
    exact Submodule.sub_mem _ (hFU _ (hPi l hl) (hPr l)) (hPi l hl)
  have hN0onX : ∀ x ∈ Xsp F, N0 x = U0 x - x := fun x hx => by rw [hN0apply, hPX x hx]
  obtain ⟨N1, hN01, hN1int⟩ := hA E S Λ huni N0 hN0int
  have hN10 : LAdj S N1 N0 := lift_adj_symm hN01
  have hN1X : ∀ x ∈ Xsp F, N1 x = 0 := fun x hx => lift_sep fun w => by
    rw [← hN01 w x, hXiso _ (hN0X w) x hx, map_zero]
  have hN1orth : ∀ x ∈ orth S (Xsp F), N1 x = 0 := fun x hx => lift_sep fun w => by
    rw [← hN01 w x, map_zero]
    have h' : x ∈ LinearMap.ker (S.hT (N0 w)) := by
      simp only [orth, Submodule.mem_iInf] at hx
      exact hx _ (hN0X w)
    exact LinearMap.mem_ker.1 h'
  have hP'P : LAdj S P' P := lift_adj_symm hPP'
  have hPP'0 : ∀ w, P (P' w) = 0 := fun w => lift_sep fun z => by
    rw [← hP'P z (P' w), hP'iso, map_zero]
  have hPN1 : ∀ y, P (N1 y) = 0 := fun y => lift_sep fun w => by
    rw [← hP'P w (N1 y), ← hN01 (P' w) y, hN0apply, hPP'0]
    simp
  have hN0N1 : ∀ y, N0 (N1 y) = 0 := fun y => by rw [hN0apply, hPN1, map_zero, sub_zero]
  have hN0iso : ∀ a b, S.hT (N0 a) (N0 b) = 0 := fun a b => hXiso _ (hN0X a) _ (hN0X b)

  have hN0pow : ∀ k x, (N0 ^ (k + 1)) x ∈ Xflag F (r - k) := by
    intro k
    induction k with
    | zero => intro x; simpa using hX_le (hN0X x)
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply]
      have hy := ih x
      rw [hN0onX _ (hXa_le _ hy)]
      have := hU0X (r - k) _ hy
      rwa [show r - k - 1 = r - (k + 1) by omega] at this
  have hN0nil : N0 ^ (r + 1) = 0 := by
    ext x
    have := hN0pow r x
    rw [Nat.sub_self, hXa0, Submodule.mem_bot] at this
    simpa using this
  have hadjpow : ∀ k a b, S.hT ((N0 ^ k) a) b = S.hT a ((N1 ^ k) b) := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [pow_succ', Module.End.mul_apply, hN01, ih, pow_succ, Module.End.mul_apply]
  have hN1nil : N1 ^ (r + 1) = 0 := by
    ext y
    refine lift_sep fun w => ?_
    rw [← hadjpow, hN0nil]
    simp

  obtain ⟨S1, hS1⟩ : ∃ S1 : Module.End E S.V, S1 = ∑ k ∈ Finset.range (r + 1), (-N1) ^ k := ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ S0 : Module.End E S.V, S0 = ∑ k ∈ Finset.range (r + 1), (-N0) ^ k := ⟨_, rfl⟩
  have hS1l : (1 + N1) * S1 = 1 := by
    have := mul_neg_geom_sum (-N1) (r + 1)
    rwa [sub_neg_eq_add, neg_pow, hN1nil, mul_zero, sub_zero, ← hS1] at this
  have hS1r : S1 * (1 + N1) = 1 := by
    have := geom_sum_mul_neg (-N1) (r + 1)
    rwa [sub_neg_eq_add, neg_pow, hN1nil, mul_zero, sub_zero, ← hS1] at this
  have hS0l : (1 + N0) * S0 = 1 := by
    have := mul_neg_geom_sum (-N0) (r + 1)
    rwa [sub_neg_eq_add, neg_pow, hN0nil, mul_zero, sub_zero, ← hS0] at this
  have hS0r : S0 * (1 + N0) = 1 := by
    have := geom_sum_mul_neg (-N0) (r + 1)
    rwa [sub_neg_eq_add, neg_pow, hN0nil, mul_zero, sub_zero, ← hS0] at this
  have hnn : ((1 + N0) * S1) * ((1 + N1) * S0) = 1 := by
    rw [mul_assoc, ← mul_assoc S1, hS1r, one_mul, hS0l]
  have hnn' : ((1 + N1) * S0) * ((1 + N0) * S1) = 1 := by
    rw [mul_assoc, ← mul_assoc S0, hS0r, one_mul, hS1l]

  let n : S.V ≃ₗ[E] S.V := LinearEquiv.ofLinearMap ((1 + N0) * S1) ((1 + N1) * S0) hnn hnn'
  have hS1fix : ∀ x, N1 x = 0 → S1 x = x := by
    intro x hx
    rw [hS1, LinearMap.sum_apply, Finset.sum_range_succ', pow_zero, Module.End.one_apply,
      Finset.sum_eq_zero fun k _ => by
        rw [pow_succ, Module.End.mul_apply, LinearMap.neg_apply, hx, neg_zero, map_zero], zero_add]
  have hnfix : ∀ x, N1 x = 0 → n x = x + N0 x := by
    intro x hx
    show ((1 + N0) * S1) x = x + N0 x
    rw [Module.End.mul_apply, hS1fix x hx, LinearMap.add_apply, Module.End.one_apply]
  have hiso : n ∈ Formalism.HermitianLatticesTheory.isom S.hT := by
    intro x y
    have hx : x = (1 + N1) (S1 x) := by rw [← Module.End.mul_apply, hS1l, Module.End.one_apply]
    have hy : y = (1 + N1) (S1 y) := by rw [← Module.End.mul_apply, hS1l, Module.End.one_apply]
    show S.hT (((1 + N0) * S1) x) (((1 + N0) * S1) y) = S.hT x y
    rw [Module.End.mul_apply, Module.End.mul_apply]
    conv_rhs => rw [hx, hy]
    generalize S1 x = s
    generalize S1 y = t
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add]
    rw [hN0iso s t, hN01 s t, hN10 s t, ← hN01 (N1 s) t, hN0N1]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
    ring

  have lint_pow : ∀ B : Module.End E S.V, LInt Λ B → ∀ k, LInt Λ (B ^ k) := by
    intro B hB k
    induction k with
    | zero => intro l hl; simpa using hl
    | succ k ih =>
      intro l hl
      rw [pow_succ', Module.End.mul_apply]
      exact hB _ (ih l hl)
  have lint_neg : ∀ B : Module.End E S.V, LInt Λ B → LInt Λ (-B) := fun B hB l hl => by
    rw [LinearMap.neg_apply]
    exact Submodule.neg_mem _ (hB l hl)
  have lint_sum : ∀ (f : ℕ → Module.End E S.V) (s : Finset ℕ), (∀ k ∈ s, LInt Λ (f k)) →
      LInt Λ (∑ k ∈ s, f k) := fun f s hf l hl => by
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k hk => hf k hk l hl
  have lint_one_add : ∀ B : Module.End E S.V, LInt Λ B → LInt Λ (1 + B) := fun B hB l hl => by
    rw [LinearMap.add_apply, Module.End.one_apply]
    exact Submodule.add_mem _ hl (hB l hl)
  have lint_mul : ∀ B C : Module.End E S.V, LInt Λ B → LInt Λ C → LInt Λ (B * C) :=
    fun B C hB hC l hl => by
      rw [Module.End.mul_apply]
      exact hB _ (hC l hl)
  have hnint : LInt Λ ((1 + N0) * S1) := lint_mul _ _ (lint_one_add _ hN0int)
    (hS1 ▸ lint_sum _ _ fun k _ => lint_pow _ (lint_neg _ hN1int) k)
  have hninvint : LInt Λ ((1 + N1) * S0) := lint_mul _ _ (lint_one_add _ hN1int)
    (hS0 ▸ lint_sum _ _ fun k _ => lint_pow _ (lint_neg _ hN0int) k)
  have hgmap : Formalism.HermitianLatticesTheory.gmap n Λ = Λ := by
    apply le_antisymm
    · rintro _ ⟨l, hl, rfl⟩
      exact hnint l hl
    · intro l hl
      refine ⟨((1 + N1) * S0) l, hninvint l hl, ?_⟩
      show ((1 + N0) * S1) (((1 + N1) * S0) l) = l
      rw [← Module.End.mul_apply, hnn, Module.End.one_apply]
  refine ⟨n, ⟨⟨hiso, hgmap⟩, ?_, ?_⟩, fun a => ?_⟩
  · intro j x hx
    have hxX : x ∈ Xsp F := hXa_le _ hx
    rw [hnfix x (hN1X x hxX), add_sub_cancel_left, hN0onX x hxX]
    simpa using hU0X (j + 1) x hx
  · intro x hx
    rw [hnfix x (hN1orth x hx), add_sub_cancel_left]
    exact hN0X x
  · have hx : F.fl.e a ∈ Xsp F := Submodule.subset_span ⟨a, rfl⟩
    rw [hnfix _ (hN1X _ hx), hN0onX _ hx, hU0]
    abel
end Formalism.MainNotions.BridgeLemma
