-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLdlog.xdt_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:50.360049+00:00
-- url     : https://prove2.me/submissions/b04673dd-c370-4942-9ef8-7ee3d5720d19

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_3f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLift
import Definitions.hex_7b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameTaylorClassEq
import Definitions.hex_96.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepRestrict
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_CompanionTheory_ConeLdlog_cupList_mem
import Theorems.hex_ea.hex_6a.Thm_GlobalTheory_CompanionTheory_ConeLdlog_rep_back
import Theorems.hex_cb.hex_7e.Thm_GlobalTheory_CompanionTheory_ConeLdlog_term_id
import Theorems.hex_f4.hex_f4.Thm_GlobalTheory_CompanionTheory_ConeLdlog_lift_sub_mem
import Theorems.hex_df.hex_f2.Thm_CrystallineSemistableComparison_Auxff_term_id
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_59.hex_ef.Thm_CrystallineSemistableComparison_Pb_ks_in
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_CompanionTheory_CocProd_map_map
import Theorems.hex_39.hex_5a.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_const1
import Theorems.hex_13.hex_75.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_form_one
import Theorems.hex_af.hex_1d.Thm_GlobalTheory_CompanionTheory_CupAssocC_term_id
import Theorems.hex_b0.hex_b2.Thm_GlobalTheory_CompanionTheory_CupRep_fc_mem
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_mem_FC
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLdlog
open GlobalTheory.CompanionTheory.CupRep GlobalTheory.CompanionTheory.ConeLocal.DlogApprox
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
namespace GlobalTheory.CompanionTheory.ConeLdlog
theorem _root_.solution (s : ℕ) {V : X.Opens} {n : ℕ} (t : Fin (n + 1) → Γ(X, V)) (E : Frame (sP (KS q s {V})) (n + 1))
    (ε : Γ(X, V) ≃+* (sP (KS q s {V})).A.obj E.D) (hL : IsLoc q s t E ε) (σ : ∀ T, E.D ⟶ T) (y : Γ(X, V))
    (r : ℤ) (hr : r = ((n + 1 : ℕ) : ℤ)) (x : CH.H (gr (sFil (KS q s {V})) r) (n + 1))
    (hx : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) r) (sFil (KS q s {V}) (r + 1)) (E.form σ id (ε y)) x) :
    CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) r) (sFil (KS q s {V}) (r + 1)) (xdtC s V t y) x := by
  have hF := GlobalTheory.CompanionTheory.DPFil.isFil_sFil (KS q s {V})
  have hc : E.GrConst (sFil (KS q s {V})) := hL.1
  have h5 := hL.2.2.2.2
  let ℓ : Fin (n + 1) → CH.Cn (CH.modF (sP (KS q s {V})).A) 1 := fun k =>
    addC _ fun T => liftV T.obj (ks_in q s V T.obj T.property) (t k)
  let h : Fin (n + 1) → ∀ T : (KS q s {V}).FullSubcategory, (sP (KS q s {V})).A.obj T := fun k T =>
    (show (sP (KS q s {V})).A.obj T from liftV T.obj (ks_in q s V T.obj T.property) (t k)) -
      ((sP (KS q s {V})).A.map (σ T)).hom (ε (t k))
  have hJ : ∀ k T, h k T ∈ (sP (KS q s {V})).J.S T := fun k T => lift_sub_mem q s t E ε hL σ (t k) T
  have hl : ∀ (k : Fin (n + 1)) (u : ComposableArrows (KS q s {V}).FullSubcategory 1),
      (show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from ℓ k u) -
      (∑ i, E.form σ ![i] (ee E k i) u + (h k (u.obj (Fin.last 1)) -
        ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom (h k (u.obj 0)))) = 0 := by
    intro k u
    simp only [form_one]
    have e1 : ∑ i, E.a σ i (u.map (homOfLE (Fin.zero_le (Fin.last 1)))) *
        ((sP (KS q s {V})).A.map (σ _)).hom (ee E k i) = E.a σ k (u.map (homOfLE (Fin.zero_le (Fin.last 1)))) := by
      rw [Finset.sum_eq_single k]
      · rw [show ee E k k = 1 from if_pos rfl, map_one, mul_one]
      · intro i _ hi
        rw [show ee E k i = 0 from if_neg hi, map_zero, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ _) hk
    rw [e1]
    have e2 : E.a σ k (u.map (homOfLE (Fin.zero_le (Fin.last 1)))) =
        ((sP (KS q s {V})).A.map (σ _)).hom (ε (t k)) -
        ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom
          (((sP (KS q s {V})).A.map (σ _)).hom (ε (t k))) := by
      unfold Frame.a
      rw [h5, GlobalTheory.CompanionTheory.CocProd.map_map]
    rw [e2]
    change ((show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from _) -
      ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom (show (sP (KS q s {V})).A.obj (u.obj 0) from _)) -
      (_ + (((show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from _) - _) -
      ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom ((show (sP (KS q s {V})).A.obj (u.obj 0) from _) - _))) = 0
    rw [map_sub]
    ring
  have hl' := fun k u => (hl k u).symm ▸ ((sFil (KS q s {V}) 2).S _).zero_mem
  have hlm : ∀ k, ℓ k ∈ FC (sFil (KS q s {V}) ((1 : ℕ) : ℤ)) 1 := by
    intro k
    refine mem_FC.2 fun u => ?_
    have e : vl (ℓ k) u = ((∑ i, E.form σ ![i] (ee E k i) u) + (h k (u.obj (Fin.last 1)) -
        ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom (h k (u.obj 0)))) :=
      sub_eq_zero.1 (hl k u)
    rw [e]
    refine ((sFil _ _).S _).add_mem (((sFil _ _).S _).sum_mem fun i _ => mem_FC.1 (fc_mem E σ hF ![i] _) u) ?_
    rw [Nat.cast_one, hF.one]
    exact ((sP (KS q s {V})).J.S _).sub_mem (hJ _ _) ((sP (KS q s {V})).J.map_mem _ (hJ _ _))
  refine rep_back hF E σ hc ℓ h hJ hl' (ε y) r hr x _ (fun u => ?_) hx
  subst hr
  have hb := mem_FC.1 (cupList_mem hF (n + 1) ℓ hlm) u
  have e0 : (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from xdtC s V t y u) =
      (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from CH.term (CH.modF (sP (KS q s {V})).A) u
        (zeroC _ fun T => liftV T.obj (ks_in q s V T.obj T.property) y) (CH.front (Nat.zero_add (n + 1))) (CH.front_mono _)) *
      vl (cupListC (sP (KS q s {V})).A ℓ) u := by
    have e : CH.back (Nat.zero_add (n + 1)) = id := by
      funext i
      apply Fin.ext
      simp [CH.back]
    have := term_id (cupListC (sP (KS q s {V})).A ℓ) u _ (CH.back_mono (Nat.zero_add (n + 1))) e
    change _ * (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from CH.term (CH.modF (sP (KS q s {V})).A) u _ _ _) = _
    rw [this]
  have ha : ∀ p : Fin (n + 2), ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.le_last p)))).hom
      (show (sP (KS q s {V})).A.obj (u.obj p) from liftV (u.obj p).obj (ks_in q s V (u.obj p).obj (u.obj p).property) y) -
      ((sP (KS q s {V})).A.map (σ _)).hom (ε y) ∈ (sFil (KS q s {V}) ((1 : ℕ) : ℤ)).S _ := by
    intro p
    rw [Nat.cast_one, hF.one]
    have e1 := (sP (KS q s {V})).J.map_mem (u.map (homOfLE (Fin.le_last p))) (lift_sub_mem q s t E ε hL σ y (u.obj p))
    have e2 := const1 hF hc (σ (u.obj p) ≫ u.map (homOfLE (Fin.le_last p))) (σ _) (ε y)
    have e3 := ((sP (KS q s {V})).J.S _).add_mem e1 e2
    rw [map_sub, GlobalTheory.CompanionTheory.CocProd.map_map, sub_add_sub_cancel] at e3
    exact e3
  have e4 := hF.mul _ _ _ hb (ha (CH.front (Nat.zero_add (n + 1)) (Fin.last 0)))
  have e5 : ((n + 1 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e5] at e4
  convert e4 using 1
  change (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from xdtC s V t y u) - _ = _
  have ea : (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from CH.term (CH.modF (sP (KS q s {V})).A) u
        (zeroC _ fun T => liftV T.obj (ks_in q s V T.obj T.property) y) (CH.front (Nat.zero_add (n + 1))) (CH.front_mono _)) =
      ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.le_last (CH.front (Nat.zero_add (n + 1)) (Fin.last 0)))))).hom
        (show (sP (KS q s {V})).A.obj (u.obj (CH.front (Nat.zero_add (n + 1)) (Fin.last 0))) from
          liftV (u.obj (CH.front (Nat.zero_add (n + 1)) (Fin.last 0))).obj
            (ks_in q s V _ (u.obj (CH.front (Nat.zero_add (n + 1)) (Fin.last 0))).property) y) := rfl
  rw [e0, ea]
  ring
end GlobalTheory.CompanionTheory.ConeLdlog
