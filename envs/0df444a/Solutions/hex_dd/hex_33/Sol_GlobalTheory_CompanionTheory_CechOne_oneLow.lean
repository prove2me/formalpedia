-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechOne.oneLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:11:49.879523+00:00
-- url     : https://prove2.me/submissions/36d1e153-194c-4745-a692-940a6d1f46cc

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_fe.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDApply
import Theorems.hex_90.hex_44.Thm_GlobalTheory_CompanionTheory_CechOne_mem_B_of_cls
import Theorems.hex_5c.hex_9a.Thm_GlobalTheory_CompanionTheory_CechOne_lowB
import Theorems.hex_75.hex_fb.Thm_GlobalTheory_CompanionTheory_CechOne_mem_B_of_eps
import Theorems.hex_2d.hex_ca.Thm_GlobalTheory_CompanionTheory_CechOne_exists_lift
import Theorems.hex_db.hex_34.Thm_GlobalTheory_CompanionTheory_CechOne_ent_nonempty
import Theorems.hex_49.hex_36.Thm_GlobalTheory_CompanionTheory_CechOne_mem_col_B
import Theorems.hex_f3.hex_a3.Thm_GlobalTheory_CompanionTheory_CechOne_col_B_mem
import Theorems.hex_41.hex_fe.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechOne
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
variable (A : Sy.{w} R ι)
namespace GlobalTheory.CompanionTheory.CechOne
theorem _root_.solution : OneLow := by
  intro R _ ι _ A a hD hO
  have hinj : ∀ q, Function.Injective ((aug A).ε q) := fun q =>
    (injective_iff_map_eq_zero _).2 fun x hx => by simpa using (hD q).2.1 x hx
  have hr0 : ∀ q x, (dcx A).dh 0 q x = 0 → ∃ y, (aug A).ε q y = x := fun q x hx => by
    obtain ⟨y, hy⟩ := (hD q).2.2.1 x hx
    exact ⟨y, hy.trans (one_smul _ _)⟩
  have hr : ∀ p q x, (dcx A).dh (p + 1) q x = 0 → ∃ y, (dcx A).dh p q y = x := fun p q x hx => by
    obtain ⟨y, hy⟩ := (hD q).2.2.2 p x hx
    exact ⟨y, hy.trans (one_smul _ _)⟩
  have hc : ∀ p q, q ≠ a → ∀ x, (dcx A).dv p q x = 0 → x ∈ ((dcx A).col p).B q := by
    intro p q hq x hx
    refine mem_col_B A x fun i => ?_
    have hi : (A.K (ent i)).d q (x i) = 0 := congrFun hx i
    have := hO (ent i) (ent_nonempty i) q hq
    exact mem_B_of_cls hi (Subsingleton.elim _ _)
  have hL := lowB (aug A) hr0 hr hc
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    refine mem_B_of_eps (aug A) hinj hL hj.le z.1 (hc 0 j hj.ne _ ?_)
    rw [(aug A).comm, show (A.K ∅).d j z.1 = 0 from z.2, map_zero]
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    refine mem_B_of_eps (aug A) hinj hL le_rfl z.1 (mem_col_B A _ fun i => ?_)
    have hz : (A.K (ent i)).d a ((A.res (Finset.empty_subset _)).f a z.1) = 0 := by
      rw [(A.res _).comm, show (A.K ∅).d a z.1 = 0 from z.2, map_zero]
    exact mem_B_of_cls hz (congrFun hx i)
  · intro y
    constructor
    · intro hy
      have hs : ∀ i, ∃ u : (A.K (ent i)).Z a, Submodule.Quotient.mk u = y i := fun i =>
        Submodule.Quotient.mk_surjective _ (y i)
      choose u hu using hs
      let u' : (dcx A).X 0 a := fun i => (u i).1
      have hv : (dcx A).dv 0 a u' = 0 := funext fun i => (u i).2
      have hd : (dcx A).dh 0 a u' ∈ ((dcx A).col 1).B a := by
        refine mem_col_B A _ fun t => ?_
        have h := congrFun hy t
        rw [cech_d_apply, Fin.sum_univ_two, ← hu, ← hu] at h
        have hz : (A.K (ent t)).d a ((dcx A).dh 0 a u' t) = 0 := congrFun ((dcx A).hv 0 a u' ▸ (by rw [hv, map_zero] : (dcx A).dh 0 (a + 1) ((dcx A).dv 0 a u') = 0)) t
        refine mem_B_of_cls hz ?_
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at h
        have e : (⟨(dcx A).dh 0 a u' t, hz⟩ : (A.K (ent t)).Z a) =
            (A.res (ent_comp t (Fin.succAbove 0))).mapZ a (u (t ∘ Fin.succAbove 0)) -
              (A.res (ent_comp t (Fin.succAbove 1))).mapZ a (u (t ∘ Fin.succAbove 1)) := by
          refine Subtype.ext ?_
          change (A.term a).cech.d 0 u' t = _
          rw [cech_d_apply, Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
          exact (sub_eq_add_neg _ _).symm
        change Submodule.Quotient.mk (⟨(dcx A).dh 0 a u' t, hz⟩ : (A.K (ent t)).Z a) = 0
        rw [e, Submodule.Quotient.mk_sub, sub_eq_add_neg]
        exact h
      obtain ⟨z, b, hz, hb, e⟩ := exists_lift (aug A) hinj hr0 hL u' hv hd
      refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
      funext i
      rw [← hu]
      change Submodule.Quotient.mk ((A.res (Finset.empty_subset _)).mapZ a ⟨z, hz⟩) = Submodule.Quotient.mk (u i)
      refine (Submodule.Quotient.eq _).2 ?_
      have hbi := col_B_mem A b hb i
      have e' : (A.term a).aug z i + b i = (u i).1 := congrFun e i
      have e2 : (A.term a).aug z i - (u i).1 = -(b i) := by
        rw [← e']
        abel
      change (A.term a).aug z i - (u i).1 ∈ (A.K (ent i)).B a
      rw [e2]
      exact neg_mem hbi
    · rintro ⟨x, rfl⟩
      exact d_aug _ x
end GlobalTheory.CompanionTheory.CechOne
