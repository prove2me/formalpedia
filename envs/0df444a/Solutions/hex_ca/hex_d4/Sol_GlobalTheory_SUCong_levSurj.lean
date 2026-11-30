-- Prove2me | solution 1 for GlobalTheory.SUCong.levSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:22:01.424172+00:00
-- url     : https://prove2.me/submissions/64ffcf61-8962-4069-9e6a-1d34101584c5

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElementStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVectorStatement
import Definitions.hex_b0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDetStatement
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew
import Theorems.hex_a4.hex_3c.Thm_GlobalTheory_SUCong_levSurj_core
import Theorems.hex_17.hex_59.Thm_GlobalTheory_SUCong_levSurj_cancel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong
namespace GlobalTheory.SUCong
theorem _root_.solution : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ), GoodRing S σ ϖ q → GoodForm S σ H → 1 ≤ k →
    ∀ Y : Matrix n n (Res S ϖ), Y ∈ skewTr S σ H ϖ →
      ∃ g ∈ congSU S σ H ϖ k, levMap S ϖ k (g : Matrix n n A) = Y := by
  intro A _ n _ _ S σ H ϖ q k hR hF hk Y hY
  obtain ⟨hσσ, hσS, hϖS, hσϖ, hnzd, ⟨w, hwS, hw1, ⟨u, huS, hwu⟩, -⟩, hloc, -⟩ := hR
  obtain ⟨hHS, hHh, H', hH'S, hHH'⟩ := hF
  obtain ⟨X₀, hX₀S, hYX, hskew, htrace⟩ := hY
  by_cases hn : IsEmpty n
  · exact ⟨1, one_mem _, funext fun i => isEmptyElim i⟩
  rw [not_isEmpty_iff] at hn
  let p : S := ⟨ϖ, hϖS⟩
  have hpI : p ∈ piIdeal S ϖ := Ideal.subset_span (show (p : A) = ϖ from rfl)
  by_cases hnt : ∃ s : S, p * s = 1
  · refine ⟨1, one_mem _, funext fun i => funext fun j => ?_⟩
    obtain ⟨s, hs⟩ := hnt
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (levMap S ϖ k ((1 : GL n A) : Matrix n n A) i j)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (Y i j)
    rw [← ha, ← hb, Ideal.Quotient.eq]
    have : a - b = p * (s * (a - b)) := by rw [← mul_assoc, hs, one_mul]
    rw [this]; exact Ideal.mul_mem_right _ _ hpI
  haveI := hn
  let τ : S →+* S := (σ.comp S.subtype).codRestrict S (fun x => hσS x x.2)
  have hτv : ∀ a : S, (τ a : A) = σ a := fun a => rfl
  have hτ : ∀ a, τ (τ a) = a := fun a => Subtype.ext (hσσ a)
  have hp : τ p = p := Subtype.ext hσϖ
  let wS : S := ⟨w, hwS⟩
  let vS : S := ⟨u, huS⟩
  have hw : wS + τ wS = 1 := Subtype.ext hw1
  have hv : (wS - τ wS) * vS = 1 := Subtype.ext hwu
  have hlocS : ∀ a : S, τ a = a → (¬ ∃ s, a = p * s) → IsUnit a := by
    intro a ha hna
    obtain ⟨b, hb, hab⟩ := hloc a a.2 (congrArg Subtype.val ha) (by
      rintro ⟨s, hs, he⟩
      exact hna ⟨⟨s, hs⟩, Subtype.ext (by simpa using he)⟩)
    exact ⟨⟨a, ⟨b, hb⟩, Subtype.ext hab, Subtype.ext (by rw [mul_comm]; exact hab)⟩, rfl⟩
  let HS : Matrix n n S := fun i j => ⟨H i j, hHS i j⟩
  let H'S : Matrix n n S := fun i j => ⟨H' i j, hH'S i j⟩
  let X₀S : Matrix n n S := fun i j => ⟨X₀ i j, hX₀S i j⟩
  have hinj : Function.Injective (fun M : Matrix n n S => M.map S.subtype) :=
    Matrix.map_injective Subtype.val_injective
  have hcTm : ∀ M : Matrix n n S, (Formalism.UG.cT τ M).map S.subtype = Formalism.UG.cT σ (M.map S.subtype) :=
    fun M => rfl
  have hHm : HS.map S.subtype = H := rfl
  have hH'm : H'S.map S.subtype = H' := rfl
  have hX₀m : X₀S.map S.subtype = X₀ := rfl
  have hHSh : Formalism.UG.cT τ HS = HS := hinj (by simp only; rw [hcTm, hHm, hHh])
  have hHHS : HS * H'S = 1 := hinj (by simp only; rw [Matrix.map_mul, hHm, hH'm, hHH', Matrix.map_one _ (map_zero _) (map_one _)])
  choose N hNS hNe using hskew
  let NS : Matrix n n S := fun i j => ⟨N i j, hNS i j⟩
  have hX₀S' : Formalism.UG.cT τ X₀S * HS + HS * X₀S = p • NS := by
    apply hinj; simp only
    rw [Matrix.map_add _ (map_add S.subtype), Matrix.map_mul, Matrix.map_mul, hcTm, hHm, hX₀m]
    ext i j
    rw [hNe i j, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, pow_one]
    rfl
  obtain ⟨t, htS, hte⟩ := htrace
  have htr : X₀S.trace = p * ⟨t, htS⟩ := by
    apply Subtype.ext
    have : ((X₀S.trace : S) : A) = X₀.trace := AddMonoidHom.map_trace S.subtype.toAddMonoidHom X₀S
    rw [this, hte, pow_one]; rfl
  obtain ⟨g, X', D, hgu, hgd, hge, hX'⟩ := levSurj_core τ HS H'S X₀S NS p wS vS ⟨t, htS⟩ k hτ hp hw hv
    hlocS hnt hHSh hHHS hX₀S' htr hk
  let gU : GL n S := Matrix.nonsingInvUnit g (by rw [hgd]; exact isUnit_one)
  have hgA : ((Formalism.UG.bc S.subtype gU : GL n A) : Matrix n n A) = g.map S.subtype := rfl
  have hgA1 : g.map S.subtype = 1 + ϖ ^ k • X'.map S.subtype := by
    rw [hge]; ext i j; simp [Matrix.one_apply, p]; split_ifs <;> simp
  refine ⟨Formalism.UG.bc S.subtype gU, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show Formalism.UG.cT σ _ * H * _ = H
    rw [hgA, ← hcTm, ← hHm, ← Matrix.map_mul, ← Matrix.map_mul, hgu]
  · rw [hgA, show g.map S.subtype = S.subtype.mapMatrix g from rfl, ← RingHom.map_det, hgd, map_one]
  · intro i j; rw [hgA]; exact (g i j).2
  · intro i j; rw [← map_inv]; exact ((gU⁻¹ : GL n S) : Matrix n n S) i j |>.2
  · intro i j; rw [hgA, hgA1]; exact ⟨X' i j, (X' i j).2, by simp⟩
  · funext i j
    have hI : InPow S ϖ k ((((Formalism.UG.bc S.subtype gU : GL n A) : Matrix n n A) - 1) i j) :=
      ⟨X' i j, (X' i j).2, by rw [hgA, hgA1]; simp⟩
    simp only [levMap, dif_pos hI]
    obtain ⟨hcS, hce⟩ := Classical.choose_spec hI
    have hc : Classical.choose hI = X' i j := by
      apply levSurj_cancel ϖ hnzd k
      rw [← hce, hgA, hgA1]; simp
    rw [hYX i j]
    simp only [red, hc, (X' i j).2, hX₀S i j, dif_pos]
    rw [Ideal.Quotient.eq]
    have : X' i j - X₀S i j = p * D i j := by rw [hX']; simp
    simp only [Subtype.coe_eta]
    rw [show (⟨X₀ i j, hX₀S i j⟩ : S) = X₀S i j from rfl, this]
    exact Ideal.mul_mem_right _ _ hpI
end GlobalTheory.SUCong
