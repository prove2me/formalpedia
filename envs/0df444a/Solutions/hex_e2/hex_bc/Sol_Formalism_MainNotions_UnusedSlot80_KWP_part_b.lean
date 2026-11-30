-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KWP.part_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:45:31.584667+00:00
-- url     : https://prove2.me/submissions/71f8f19a-9b28-4f6f-93b4-d59eaa2c7799

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
import Theorems.hex_57.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_KWP_raise
import Theorems.hex_91.hex_af.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_add
import Theorems.hex_bf.hex_d5.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_zero
import Theorems.hex_8d.hex_c9.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_num_drop
import Theorems.hex_b6.hex_46.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_den_mul
import Theorems.hex_42.hex_26.Thm_Formalism_MainNotions_UnusedSlot80_KWP_prod_ps_mem
import Theorems.hex_93.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_KWP_level_form
import Theorems.hex_25.hex_a0.Thm_Formalism_MainNotions_UnusedSlot80_KWP_mmDen_eq
import Theorems.hex_1a.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_KWP_nnDen_eq
import Theorems.hex_2c.hex_0c.Thm_Formalism_MainNotions_UnusedSlot80_KWP_mmF_le_H
import Theorems.hex_52.hex_06.Thm_Formalism_MainNotions_UnusedSlot80_KWP_nnDF_le_H
import Theorems.hex_f6.hex_23.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inId_of_inFr
import Theorems.hex_e4.hex_3f.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_of_inId
import Theorems.hex_fa.hex_7a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP_pp__eq_3a9438b041d0
import Theorems.hex_44.hex_ff.Thm_Formalism_MainNotions_UnusedSlot80_KWP_mem_JS_thin
import Theorems.hex_1f.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_KWP_mem_JS_up
import Theorems.hex_01.hex_8b.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inId_Lam
import Theorems.hex_62.hex_c2.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_Lam
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_91.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_aeval
import Theorems.hex_7c.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_nnDen_eq
import Theorems.hex_d6.hex_24.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_mmDen_eq
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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


section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
section ThetaShiftProofs
open Formalism.MainNotions.LocalTheoryWindows
end ThetaShiftProofs
section Pi0
open Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates
end Pi0
section Down
end Down
section Main
open Formalism.MainNotions.LocalTheoryWindows
private theorem nnDF_le_mmF (A : ArcP n) (τ : Formalism.MainNotions.LocalTheoryWindows.LT) : nnDF τ ≤ mmF A τ := by
  cases τ with
  | thin => exact Nat.zero_le _
  | up b => exact Nat.le_add_right b A.S
  | down b => exact le_rfl
end Main
end Formalism.MainNotions.UnusedSlot80.KWP
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
open Formalism.MainNotions.LocalTheoryWindows
namespace Formalism.MainNotions.UnusedSlot80.KWP
theorem _root_.solution (hKL : KillerLevCore W) (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5 : 5 ≤ PD.p) (hS : PsStable W)
    (hπ : W.π₀ ∈ W.AΔ) (hRAT : Formalism.MainNotions.UnusedSlot80.CutU.RATCore W) (A : ArcP n) (hOK : A.OK) {c : ZMod n}
    (hc : c ∈ A.cuts) {f : W.EE} (h1 : InFr W c 1 (abelian₂ W A c (A.len c)) f)
    (h2 : InFr W c 1 (mmDen W A c) f) :
    InFr W c 1 (nnDen W A c) (PPγ W (A.len c) (A.JS c) f) := by
  obtain ⟨α, hα_def⟩ : ∃ α : ℕ → ℤ,
      α = fun t : ℕ => ((0 : ℕ) : ℤ) - (mmF A (A.ty (c - (t : ZMod n))) : ℕ) := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E : ℕ → ℤ,
      E = fun t : ℕ => ((0 : ℕ) : ℤ) - (nnDF (A.ty (c - (t : ZMod n))) : ℕ) := ⟨_, rfl⟩
  have hαt : ∀ t : ℕ, α t = ((0 : ℕ) : ℤ) - (mmF A (A.ty (c - (t : ZMod n))) : ℕ) := fun t => by rw [hα_def]
  have hEt : ∀ t : ℕ, E t = ((0 : ℕ) : ℤ) - (nnDF (A.ty (c - (t : ZMod n))) : ℕ) := fun t => by rw [hE_def]
  have hf2 : InId W c (A.len c) α f := by
    rw [hα_def]
    refine inId_of_inFr W (A.len c) (fun _ => 0) (fun t => mmF A (A.ty (c - (t : ZMod n))))
      (fun _ _ => Or.inl rfl) ?_
    simp only [pow_zero, Finset.prod_const_one]
    rw [mmDen_eq] at h2
    exact h2
  have hg := Formalism.MainNotions.UnusedSlot80.KL.inId_aeval (W := W) hS
    (∑ k ∈ Finset.range (PD.p ^ A.len c), (Polynomial.X : Polynomial O) ^ k) f hf2
  have hLam : InFr W c 1 (abelian₂ W A c (A.len c)) (PPγ W (A.len c) (A.JS c) f) :=
    inFr_Lam W (Formalism.MainNotions.UnusedSlot80.KL.inId_aeval (W := W) hS (PPO W (A.len c) (A.JS c)) f (inId_Lam W h1))
  have hE : ∀ s < A.len c, -(A.Hs c (A.len c) s : ℤ) ≤ E s ∧ E s ≤ A.Hs c (A.len c) s := by
    intro s hs
    have := nnDF_le_H A hOK hc hs
    rw [hEt]
    constructor <;> omega
  have hdec : ∀ s < A.len c, ∃ κ : ℕ, ∃ f₁ f₂ : W.EE,
      lE W κ * PPγ W (A.len c) (A.JS c) f = f₁ + f₂ ∧
      InFr W c (ps W s ^ (E s).toNat)
        (ps W s ^ (-(E s)).toNat * ∏ t ∈ (Finset.range (A.len c)).erase s, ps W t ^ A.Hs c (A.len c) t) f₁ ∧
      InFr W c (W.π₀ * abelian₂ W A c (A.len c)) 1 f₂ := by
    intro s hs
    have hq : α s + ((mmF A (A.ty (c - (s : ZMod n))) - nnDF (A.ty (c - (s : ZMod n))) : ℕ) : ℤ) = E s := by
      have := nnDF_le_mmF A (A.ty (c - (s : ZMod n)))
      rw [hαt, hEt]
      omega
    have hT : Finset.Ico (α s) (α s + ((mmF A (A.ty (c - (s : ZMod n))) - nnDF (A.ty (c - (s : ZMod n))) : ℕ) : ℤ)) ⊆
        (A.JS c).erase 0 := by
      intro i hi
      rw [Finset.mem_Ico, hαt] at hi
      rw [Finset.mem_erase]
      cases hty : A.ty (c - (s : ZMod n)) with
      | thin =>
        rw [hty] at hi
        simp only [mmF, nnDF] at hi
        exact ⟨by omega, mem_JS_thin A hs hty (by omega) (by omega)⟩
      | up b =>
        rw [hty] at hi
        simp only [mmF, nnDF] at hi
        exact ⟨by omega, mem_JS_up A hs hty (Finset.mem_Ico.2 ⟨by omega, by omega⟩)⟩
      | down b =>
        rw [hty] at hi
        simp only [mmF, nnDF] at hi
        exfalso; omega
    obtain ⟨κ, hκ⟩ := raise W hKL hCA hS hg hs _ _ hT
    rw [hq] at hκ
    have hκ' : InId W c (A.len c) (Function.update α s (E s)) (lE W κ * PPγ W (A.len c) (A.JS c) f) := by
      rw [ppγ_eq]; exact hκ
    have hα' : ∀ t ∈ (Finset.range (A.len c)).erase s, -(A.Hs c (A.len c) t : ℤ) ≤ α t := by
      intro t ht
      have ht' := Finset.mem_range.1 (Finset.mem_of_mem_erase ht)
      have := mmF_le_H A hOK hc ht'
      rw [hαt]
      omega
    exact ⟨κ, _, 0, (add_zero _).symm,
      level_form W hπ (Finset.mem_range.2 hs) α (E s) (A.Hs c (A.len c)) hα' hκ', inFr_zero W c _ _⟩
  obtain ⟨f₁, f₂, hsum, hf₁, hf₂⟩ := hRAT hCA h5 A c (A.len c) 0 E (Nat.zero_le 1) hE _ hLam hdec
    (fun h => absurd h (by decide))
  have hf₁' : InFr W c 1 (nnDen W A c) f₁ := by
    rw [pow_zero, one_mul] at hf₁
    have hi : InId W c (A.len c) E f₁ := hf₁
    rw [hE_def] at hi
    have h' := inFr_of_inId W (A.len c) (fun _ => 0) (fun t => nnDF (A.ty (c - (t : ZMod n))))
      (fun _ _ => Or.inl rfl) hi
    simp only [pow_zero, Finset.prod_const_one] at h'
    rw [nnDen_eq]
    exact h'
  have hnn : nnDen W A c ∈ W.AΔ := by
    rw [nnDen_eq]; exact prod_ps_mem W hπ _ _
  have hLm : abelian₂ W A c (A.len c) ∈ W.AΔ := by
    unfold abelian₂; exact prod_ps_mem W hπ _ _
  have hf₂' : InFr W c 1 (nnDen W A c) f₂ := by
    have h' := inFr_den_mul W hnn hf₂
    rw [one_mul] at h'
    rw [← one_mul (W.π₀ * abelian₂ W A c (A.len c))] at h'
    exact inFr_num_drop W (mul_mem hπ hLm) h'
  rw [hsum]
  exact inFr_add W hf₁' hf₂'
end Formalism.MainNotions.UnusedSlot80.KWP
