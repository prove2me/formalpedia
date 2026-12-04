-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLRestr.rep_xdt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:08.856597+00:00
-- url     : https://prove2.me/submissions/ffcd0add-37e7-42bd-a128-dd99633cbb01

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_7b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameTaylorClassEq
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_f5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentativeStatement
import Definitions.hex_d9.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameDerivationCompatStatement
import Definitions.hex_b8.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepDerivationCompat
import Theorems.hex_b1.hex_8c.Thm_GlobalTheory_CompanionTheory_ConeLRestr_cupList_mem
import Theorems.hex_2d.hex_d4.Thm_GlobalTheory_CompanionTheory_ConeLRestr_rep_cup
import Theorems.hex_c2.hex_74.Thm_GlobalTheory_CompanionTheory_ConeLRestr_rep_zero_cup
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_59.hex_ef.Thm_CrystallineSemistableComparison_Pb_ks_in
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_CompanionTheory_CocProd_map_map
import Theorems.hex_b1.hex_ac.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_form_one
import Theorems.hex_13.hex_75.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_form_one
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_congr
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_mem_FC
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory.CompanionTheory.CupRep GlobalTheory.CompanionTheory.CocProd
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLRestr
namespace GlobalTheory.CompanionTheory.ConeLRestr
theorem _root_.solution {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (s : ℕ) {V : X.Opens}
    (n : ℕ) (t : Fin (n + 1) → Γ(X, V)) (E : Frame (sP (KS q s {V})) (n + 1))
    (ε : Γ(X, V) ≃+* (sP (KS q s {V})).A.obj E.D) (hL : IsLoc q s t E ε) (σ : ∀ T, E.D ⟶ T) (x : Γ(X, V))
    (r : ℤ) (hr : r = ((n + 1 : ℕ) : ℤ)) (cl : HQ (KS q s {V}) r (r + 1) (n + 1))
    (h : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) r) (sFil (KS q s {V}) (r + 1)) (E.form σ id (ε x)) cl) :
    CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) r) (sFil (KS q s {V}) (r + 1)) (xdtC s V t x) cl := by
  have hF := GlobalTheory.CompanionTheory.DPFil.isFil_sFil (KS q s {V})
  obtain ⟨hc, -, -, h4, h5⟩ := hL
  have hlift : ∀ (g : Γ(X, V)) (T : (KS q s {V}).FullSubcategory),
      Ideal.Quotient.mk T.obj.J (liftV T.obj (ks_in q s V T.obj T.property) g) = ev T.obj (ks_in q s V T.obj T.property) g :=
    fun g T => Classical.choose_spec (Ideal.Quotient.mk_surjective (ev T.obj (ks_in q s V T.obj T.property) g))
  have hlJ : ∀ (g : Γ(X, V)) (T : (KS q s {V}).FullSubcategory),
      (show (sP (KS q s {V})).A.obj T from liftV T.obj (ks_in q s V T.obj T.property) g) -
        ((sP (KS q s {V})).A.map (σ T)).hom (ε g) ∈ (sP (KS q s {V})).J.S T :=
    fun g T => Ideal.Quotient.eq.1 ((hlift g T).trans (h4 T (σ T) g))
  let l : Fin (n + 1) → ∀ T : (KS q s {V}).FullSubcategory, T.obj.B :=
    fun k T => liftV T.obj (ks_in q s V T.obj T.property) (t k)
  let hh : Fin (n + 1) → ∀ T, (sP (KS q s {V})).A.obj T :=
    fun k T => (show (sP (KS q s {V})).A.obj T from l k T) - ((sP (KS q s {V})).A.map (σ T)).hom (ε (t k))
  let cc : Fin (n + 1) → Fin (n + 1) → (sP (KS q s {V})).A.obj E.D := fun k i => if k = i then 1 else 0
  have cc_self : ∀ k, cc k k = 1 := fun k => if_pos rfl
  have cc_ne : ∀ {k i : Fin (n + 1)}, k ≠ i → cc k i = 0 := fun h => if_neg h
  let ℓ : Fin (n + 1) → CH.Cn (CH.modF (sP (KS q s {V})).A) 1 := fun k => addC (KS q s {V}) (l k)
  have heq : ∀ (k : Fin (n + 1)) (u : ComposableArrows (KS q s {V}).FullSubcategory 1),
      (show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from ℓ k u) =
        E.a σ k (u.map (homOfLE (Fin.zero_le (Fin.last 1)))) + (hh k (u.obj (Fin.last 1)) -
          ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom (hh k (u.obj 0))) := by
    intro k u
    have e1 : E.a σ k (u.map (homOfLE (Fin.zero_le (Fin.last 1)))) = _ := h5 k (σ _ ≫ u.map (homOfLE (Fin.zero_le (Fin.last 1)))) (σ _)
    rw [e1]
    simp only [hh, map_sub, map_map]
    change (show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from l k _) -
      ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom (l k _) = _
    ring
  have hJ : ∀ k T, hh k T ∈ (sP (KS q s {V})).J.S T := fun k T => hlJ (t k) T
  have hl : ∀ (k : Fin (n + 1)) (u : ComposableArrows (KS q s {V}).FullSubcategory 1),
      (show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from ℓ k u) -
      (∑ i, E.form σ ![i] (cc k i) u + (hh k (u.obj (Fin.last 1)) -
        ((sP (KS q s {V})).A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom (hh k (u.obj 0)))) ∈ (sFil (KS q s {V}) 2).S _ := by
    intro k u
    rw [heq]
    simp only [GlobalTheory.CompanionTheory.ConeLocal.DlogApprox.form_one]
    rw [Finset.sum_eq_single k]
    · rw [cc_self, map_one, mul_one, sub_self]
      exact Ideal.zero_mem _
    · intro i _ hi
      rw [cc_ne (Ne.symm hi), map_zero, mul_zero]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  have hmem : ∀ k, ℓ k ∈ FC (sFil (KS q s {V}) ((1 : ℕ) : ℤ)) 1 := by
    intro k
    refine mem_FC.2 fun u => ?_
    rw [Nat.cast_one, hF.one]
    have e := heq k u
    change (show (sP (KS q s {V})).A.obj (u.obj (Fin.last 1)) from ℓ k u) ∈ _
    rw [e]
    exact Ideal.add_mem _ (E.mem k _ _) (Ideal.sub_mem _ (hJ k _) ((sP (KS q s {V})).J.map_mem _ (hJ k _)))
  have h1 : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) r) (sFil (KS q s {V}) (r + 1))
      (fun u => ∑ I : Fin (n + 1) → Fin (n + 1), E.form σ I (ε x * ∏ k, cc k (I k)) u) cl := by
    refine rep_congr h fun u => ?_
    have e : ∑ I : Fin (n + 1) → Fin (n + 1), E.form σ I (ε x * ∏ k, cc k (I k)) u = E.form σ id (ε x) u := by
      rw [Finset.sum_eq_single id]
      · have e0 : ∏ k, cc k (id k) = 1 := Finset.prod_eq_one fun k _ => cc_self k
        rw [e0, mul_one]
      · intro I _ hI
        obtain ⟨k, hk⟩ := Function.ne_iff.1 hI
        have e0 : ∏ k, cc k (I k) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (cc_ne (Ne.symm hk))
        rw [e0, mul_zero]
        unfold Frame.form
        simp
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    rw [e, sub_self]
    exact Ideal.zero_mem _
  have h2 := rep_cup hF E σ hc n ℓ cc hh hJ hl (ε x) r hr cl h1
  exact rep_zero_cup hF E σ hc (n + 1) _ (cupList_mem hF _ ℓ hmem) _ (ε x) (fun s0 => hlJ x _) r hr cl h2
end GlobalTheory.CompanionTheory.ConeLRestr
