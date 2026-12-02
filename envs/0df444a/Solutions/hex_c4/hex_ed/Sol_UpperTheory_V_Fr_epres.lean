-- Prove2me | solution 1 for UpperTheory.V.Fr.epres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:25:58.392426+00:00
-- url     : https://prove2.me/submissions/651786d6-84cb-40e4-b2a3-40eaebe6c45c

import Definitions.hex_b1.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_DefIso
import Definitions.hex_d5.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ZpowWNe
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_7b.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ConjVal
import Definitions.hex_17.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrOpen
import Definitions.hex_da.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrBstab
import Definitions.hex_d5.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrDual
import Definitions.hex_67.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrGood
import Definitions.hex_e6.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrRes
import Definitions.hex_f6.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpVars
import Definitions.hex_c1.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpRels
import Definitions.hex_2f.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MemSpanX
import Definitions.hex_4e.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpOddSpanX
import Definitions.hex_e4.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_NegOneZpowSg
import Definitions.hex_9f.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SgZero
import Definitions.hex_0c.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ExistsPaddedFamily
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpGbox
import Definitions.hex_e3.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ZeroOfNeg
import Definitions.hex_ba.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpDimb
import Definitions.hex_64.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CwZero
import Definitions.hex_56.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrpOfMemSucc
import Definitions.hex_f6.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LieTMem
import Definitions.hex_07.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpHasobs
import Definitions.hex_f6.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpMazur
import Definitions.hex_e7.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SumLe
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_48.hex_0d.Thm_UpperTheory_V_Fr_def_iso
import Theorems.hex_f4.hex_53.Thm_UpperTheory_V_Fr_ep_cw
import Theorems.hex_69.hex_73.Thm_UpperTheory_V_Fr_ep_der
import Theorems.hex_86.hex_a9.Thm_UpperTheory_V_Fr_ep_dimb
import Theorems.hex_df.hex_ac.Thm_UpperTheory_V_Fr_ep_ee
import Theorems.hex_aa.hex_fc.Thm_UpperTheory_V_Fr_ep_ev
import Theorems.hex_2b.hex_40.Thm_UpperTheory_V_Fr_ep_gbox
import Theorems.hex_57.hex_0a.Thm_UpperTheory_V_Fr_ep_hasobs
import Theorems.hex_c2.hex_0a.Thm_UpperTheory_V_Fr_ep_inv
import Theorems.hex_fc.hex_80.Thm_UpperTheory_V_Fr_ep_mazur
import Theorems.hex_58.hex_4d.Thm_UpperTheory_V_Fr_ep_odd
import Theorems.hex_23.hex_95.Thm_UpperTheory_V_Fr_ep_pad
import Theorems.hex_81.hex_30.Thm_UpperTheory_V_Fr_ep_prp
import Theorems.hex_0f.hex_77.Thm_UpperTheory_V_Fr_ep_rels
import Theorems.hex_98.hex_02.Thm_UpperTheory_V_Fr_ep_tan
import Theorems.hex_d4.hex_45.Thm_UpperTheory_V_Fr_ep_vars
import Theorems.hex_cd.hex_58.Thm_UpperTheory_V_Fr_flag
import Theorems.hex_58.hex_de.Thm_UpperTheory_V_Fr_loc_rho
import Theorems.hex_76.hex_07.Thm_UpperTheory_V_Fr_pr_box
import Theorems.hex_bd.hex_b3.Thm_UpperTheory_V_Fr_pr_bstab
import Theorems.hex_ca.hex_60.Thm_UpperTheory_V_Fr_pr_dual
import Theorems.hex_f5.hex_d0.Thm_UpperTheory_V_Fr_pr_good
import Theorems.hex_7b.hex_02.Thm_UpperTheory_V_Fr_pr_open
import Theorems.hex_c4.hex_71.Thm_UpperTheory_V_Fr_pr_res
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
private theorem sum_ge {l : ℕ} [Fact l.Prime] {k : Type} [Field k] (F : Frame l k) (m : ℕ) (e : F.V → ℕ)
    (h : ∀ v, m ≤ e v) : m * F.d ≤ ∑ v, F.dv v * e v := by
  unfold Frame.d
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (h v)
private theorem sum_le {I : Type} [Fintype I] (m : ℕ) (e : I → ℕ) (h : ∀ v, e v ≤ m) :
    ∑ v, e v ≤ m * Fintype.card I := by
  have := Finset.sum_le_card_nsmul Finset.univ e m (fun v _ => h v)
  simpa [mul_comm] using this
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ}, F.Ok C₀ → ∀ S : Space O F 3, ∀ (x : Ideal S.A) (L : S.Loc x), S.u.ee ≤ x → Nonempty L.EPres := by
  intro l _ O _ _ _ _ F C₀ hok S x L hx
  obtain ⟨σ, hσ⟩ := ep_inv hok S x L hx
  have hbarL := pr_res hok (Or.inr rfl) S x L
  obtain ⟨φ, hφ⟩ := hbarL.1
  have hgood := pr_good hok (Or.inr rfl) (ResidueField L.O') φ _ hφ
  have h2K : (2 : ResidueField L.O') ≠ 0 := hgood.1.two
  have h2 : IsUnit (2 : L.O') := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_ofNat]
    exact h2K
  have hloc := loc_rho hok (Or.inr rfl) S x L
  have hU : NRep.Univ L.O' L.ρ := ⟨hloc.1, fun C _ _ _ ρ' hc hb => def_iso hok (Or.inr rfl) S x L C ρ' hc hb⟩
  obtain ⟨B₀, hB₀, hB₀c⟩ := pr_box hok L.R (maximalIdeal L.R) L.ρ hloc.1
    (fun v => flag hok (Or.inr rfl) S L.R (L.ι : S.A →+* L.R) v)
  obtain ⟨B, π, hBo, hBr, hG⟩ := ep_gbox L.O' h2 hok.del_c L.R σ hσ.sq L.ρ B₀ hB₀ hgood.1 hσ.ent
    (fun v i s => hσ.base (S.ψB v i s))
  have hBc : Box.Cont (maximalIdeal L.R) B := by
    unfold Box.Cont
    rw [hBr]
    exact hB₀c
  have hEv := ep_ev L.O' h2 L.R σ B π hG
  have htan := ep_tan hok L.O' h2 L.R σ hσ.sq L.ρ B π hU hBo hBc hgood.1 hG hEv hgood.2.1 hgood.2.2
  obtain ⟨a, g, p, hsurj, hvar, hpart, hhom, hmin⟩ := ep_vars L.O' h2 L.R σ hσ.sq
  obtain ⟨κ, _, f, wf, hf, hker, hind⟩ := ep_rels L.O' h2 (Fin a ⊕ Fin g) (Space.Loc.par a g) (RingHom.ker p) hhom
  let P : GPres L.O' σ := ⟨a, g, p, κ, f, wf, hsurj, hvar, hpart, hhom, hmin, hf, hker, hind⟩
  have hee : L.ρ.ee = Ideal.span (Set.range fun i => P.p (MvPowerSeries.X (Sum.inr i))) := by
    rw [ep_ee hok S x L hx σ hσ, ep_odd L.O' L.R σ P]
  have hBbOf : (Box.bar L.O' B).Of (NRep.bar L.O' L.ρ) := hBo.map _
  have hdual := pr_dual hok (Or.inr rfl) (ResidueField L.O') φ (NRep.bar L.O' L.ρ) (Box.bar L.O' B) hBbOf hφ hbarL.2
  have hprp := ep_prp h2K (Box.bar L.O' B) π hEv
  have hopen := (pr_open hok L.O' L.R B hBc).2.1
  have hopenj : ∀ j, IsOpen ((hEv.ad j).ker : Set F.Γ) := by
    intro j
    apply Subgroup.isOpen_mono _ hopen
    intro s hs
    rw [MonoidHom.mem_ker] at hs ⊢
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    simp [Box.Ev.ad_apply, hs]
  have hstab : ∀ j (v : F.V) (s : F.Gv v), ∀ X ∈ (Box.bar L.O' B).bp j v, (hEv.ad j (F.loc v s)) X ∈ (Box.bar L.O' B).bp j v := by
    intro j v s X hX
    simp only [Box.bp, Submodule.mem_comap, Submodule.subtype_apply] at hX ⊢
    rw [Box.Ev.ad_apply]
    exact pr_bstab _ _ v s _ hX
  have EC := fun j => hok.ec (ResidueField L.O') (adp (ResidueField L.O') j) (hEv.ad j) ((Box.bar L.O' B).bp j) (hopenj j) (hstab j) (hprp.2 j _ hdual)
  have hder := ep_der L.O' h2 L.R σ P
  have hdimb := ep_dimb h2K (Box.bar L.O' B) π hEv
  have hcw := fun w => ep_cw h2K (Box.bar L.O' B) π hEv (F.cw w) (hok.cw_sq w) (hok.del_cw w)
  refine ep_pad S x L σ hσ P ?_ ?_ hee
  · haveI := (EC 0).1
    have hm := ep_mazur L.O' h2 L.R σ hσ.sq P 0 _ (ep_hasobs hok L.O' h2 L.R σ hσ.sq L.ρ B π hU hBo hBc hgood.1 hG hEv 0)
    have hs1 : 4 * F.d ≤ ∑ v, F.dv v * Module.finrank (ResidueField L.O') ((Box.bar L.O' B).bp 0 v) :=
      sum_ge F 4 _ (fun v => (hdimb v).1)
    have hs2 : ∑ w, Module.finrank (ResidueField L.O') ((hEv.ad 0 (F.cw w)) - 1).ker ≤ 1 * Fintype.card F.Inf :=
      sum_le 1 _ (fun w => (hcw w).1)
    rw [hok.card_inf] at hs2
    have e := (EC 0).2
    have t := htan.2
    have d0 := hder.2.1
    omega
  · haveI := (EC 1).1
    have hm := ep_mazur L.O' h2 L.R σ hσ.sq P 1 _ (ep_hasobs hok L.O' h2 L.R σ hσ.sq L.ρ B π hU hBo hBc hgood.1 hG hEv 1)
    have hs1 : 2 * F.d ≤ ∑ v, F.dv v * Module.finrank (ResidueField L.O') ((Box.bar L.O' B).bp 1 v) :=
      sum_ge F 2 _ (fun v => (hdimb v).2)
    have hs2 : ∑ w, Module.finrank (ResidueField L.O') ((hEv.ad 1 (F.cw w)) - 1).ker ≤ 2 * Fintype.card F.Inf :=
      sum_le 2 _ (fun w => (hcw w).2)
    rw [hok.card_inf] at hs2
    have e := (EC 1).2
    have t := htan.1 1
    have d1 := hder.2.2
    omega
end UpperTheory.V.Fr
