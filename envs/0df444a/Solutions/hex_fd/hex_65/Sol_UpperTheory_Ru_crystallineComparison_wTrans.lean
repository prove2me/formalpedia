-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.wTrans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:06:00.051289+00:00
-- url     : https://prove2.me/submissions/2d67499f-d5e2-4cb5-b8d3-915d98b5c3ca

import Definitions.hex_19.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineComparison
import Definitions.hex_b1.hex_d3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFactsAlt
import Definitions.hex_38.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LiftIntegral
import Definitions.hex_22.hex_8c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnSpec
import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
import Definitions.hex_fc.hex_61.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitPointGeneric
import Theorems.hex_4f.hex_c2.Thm_CrystallineSemistableComparison_RL_expand_nat
import Theorems.hex_af.hex_07.Thm_CrystallineSemistableComparison_RL_idem_au
import Theorems.hex_14.hex_35.Thm_CrystallineSemistableComparison_RL_sharp_cong
import Theorems.hex_cb.hex_48.Thm_CrystallineSemistableComparison_RL_u_tf
import Theorems.hex_f5.hex_04.Thm_GlobalTheory_CompanionTheory_ContFn_complete
import Theorems.hex_d9.hex_f0.Thm_GlobalTheory_CompanionTheory_PAlgNat_expand_nat
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_9e.hex_69.Thm_UpperTheory_Ru_crystallineComparison_decEx
import Theorems.hex_1b.hex_6e.Thm_UpperTheory_Ru_crystallineComparison_splitEx
import Theorems.hex_5b.hex_de.Thm_UpperTheory_Ru_crystallineComparison_splitPerm
import Theorems.hex_01.hex_76.Thm_UpperTheory_Ru_crystallineComparison_testFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
section Act
variable {l : ℕ} {Y : Scheme.{0}} {J : Type} {T : J → Corr l Y} (D : WDat l T)
end Act
section Idem
variable {R : Type} [CommRing R]
private lemma coi_pi {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ j, Fintype (I j)]
    (e : ∀ j, I j → R) (he : ∀ j, CompleteOrthogonalIdempotents (e j)) :
    CompleteOrthogonalIdempotents fun τ : (∀ j, I j) => ∏ j, e j (τ j) := by
  refine ⟨⟨fun τ => ?_, fun τ τ' h => ?_⟩, ?_⟩
  · change (∏ j, e j (τ j)) * (∏ j, e j (τ j)) = ∏ j, e j (τ j)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (he j).toOrthogonalIdempotents.idem (τ j)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    change (∏ j, e j (τ j)) * (∏ j, e j (τ' j)) = 0
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((he j).toOrthogonalIdempotents.ortho hj)
  · have h : ∏ j, ∑ i, e j i = 1 := by simp [fun j => (he j).complete]
    rw [Finset.prod_univ_sum] at h
    simpa [Fintype.piFinset_univ] using h
end Idem
variable {l : ℕ} [Fact l.Prime]
private lemma lift_coi (A : PAlg l) {I : Type} [Fintype I] (e : I → A.U)
    (he : CompleteOrthogonalIdempotents e) :
    ∃ e₀ : I → A.A, CompleteOrthogonalIdempotents e₀ ∧ ∀ i, A.sharp (e₀ i) = e i := by
  classical
  have s1 : A.sharp 1 = 1 := map_one _
  have s0 : A.sharp 0 = 0 := by
    have := (RL.sharp_cong A).2.2 1 IsIdempotentElem.one
    simpa [s1] using this
  have hsub : ∀ a : A.A, IsIdempotentElem a → A.sharp (1 - a) = 1 - A.sharp a := (RL.sharp_cong A).2.2
  have h := fun i => (RL.idem_au A (e i) (he.toOrthogonalIdempotents.idem i)).exists
  choose e₀ h1 h2 using h
  have hz : ∀ a : A.A, IsIdempotentElem a → A.sharp a = 0 → a = 0 := fun a ha hs =>
    (RL.idem_au A 0 IsIdempotentElem.zero).unique ⟨ha, hs⟩ ⟨IsIdempotentElem.zero, s0⟩
  have ho : ∀ a : A.A, IsIdempotentElem a → A.sharp a = 1 → a = 1 := fun a ha hs =>
    (RL.idem_au A 1 IsIdempotentElem.one).unique ⟨ha, hs⟩ ⟨IsIdempotentElem.one, s1⟩
  have hort : ∀ i j, i ≠ j → e₀ i * e₀ j = 0 := fun i j hij =>
    hz _ ((h1 i).mul (h1 j)) (by
      rw [map_mul, h2, h2]
      exact he.toOrthogonalIdempotents.ortho hij)
  have hsum : ∀ s : Finset I, IsIdempotentElem (∑ i ∈ s, e₀ i) ∧ A.sharp (∑ i ∈ s, e₀ i) = ∑ i ∈ s, e i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using IsIdempotentElem.zero, by simpa using s0⟩
    | insert a s ha ih =>
      obtain ⟨i1, i2⟩ := ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hbc : e₀ a * ∑ i ∈ s, e₀ i = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun i hi => hort a i fun h => ha (h ▸ hi)
      have hid : IsIdempotentElem (e₀ a + ∑ i ∈ s, e₀ i) := by
        have e1 : e₀ a * e₀ a = e₀ a := h1 a
        have e2 : (∑ i ∈ s, e₀ i) * (∑ i ∈ s, e₀ i) = ∑ i ∈ s, e₀ i := i1
        change (e₀ a + ∑ i ∈ s, e₀ i) * (e₀ a + ∑ i ∈ s, e₀ i) = _
        rw [add_mul, mul_add, mul_add, e1, e2, hbc, mul_comm, hbc]
        simp
      refine ⟨hid, ?_⟩
      have hx : e₀ a + ∑ i ∈ s, e₀ i = 1 - (1 - e₀ a) * (1 - ∑ i ∈ s, e₀ i) := by
        linear_combination hbc
      have hm : A.sharp (e₀ a) * A.sharp (∑ i ∈ s, e₀ i) = 0 := by
        rw [← map_mul, hbc, s0]
      rw [hx, hsub _ ((h1 a).one_sub.mul i1.one_sub), map_mul, hsub _ (h1 a), hsub _ i1, h2, ← i2]
      rw [h2] at hm
      linear_combination -hm
  refine ⟨e₀, ⟨⟨h1, fun i j hij => hort i j hij⟩, ?_⟩, h2⟩
  obtain ⟨i1, i2⟩ := hsum Finset.univ
  exact ho _ i1 (by rw [i2, he.complete])
variable {O : Type} [CommRing O] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of O)} {J : Type}
  {T : J → Corr l Y}
end UpperTheory.Ru.crystallineComparison
end
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    UpperTheory.Ru.crystallineComparison.WTrans := by
  intro l _ O _ Y q κ J _ _ T D
  refine ⟨fun σ => gAct κ D σ, ?_, ?_, ?_⟩
  · intro σ
    ext A w
    refine Subtype.ext ?_
    exact (act_spec D (RL.u_tf A).1 w.1 σ).1
  · intro A y
    have hT := testFacts l A.obj A.property
    have hz : ∀ j, ∃ z : Fin (T j).d → (Spec (CommRingCat.of A.obj.U) ⟶ (T j).Z), (∀ i, z i ≫ (T j).p = y.1) ∧
        SplitOn (T j).p (awayPt l A.obj.U ≫ y.1) fun i => awayPt l A.obj.U ≫ z i := fun j =>
      splitEx l Fact.out Y (T j) A.obj.U hT.1 hT.2.1 hT.2.2.1 y.1
    choose z hz hs using hz
    obtain ⟨w, ⟨hw, -⟩, -⟩ := D.univ A.obj.U hT.1 y.1 z hz hs
    exact ⟨⟨w, by rw [← Category.assoc, hw]; exact y.2⟩, Subtype.ext hw⟩
  · intro A w w' hp
    have hT := testFacts l A.obj A.property
    have hww : w.1 ≫ D.π = w'.1 ≫ D.π := congrArg Subtype.val hp
    have hperm : ∀ j, ∃ e : Equiv.Perm (Fin (T j).d) → A.obj.U, CompleteOrthogonalIdempotents e ∧
        ∀ (σ : Equiv.Perm (Fin (T j).d)) (V : Type) [CommRing V] (ρ : A.obj.U →+* V), ρ (e σ) = 1 → ∀ i,
          Spec.map (CommRingCat.ofHom ρ) ≫ w'.1 ≫ D.s j i = Spec.map (CommRingCat.ofHom ρ) ≫ w.1 ≫ D.s j (σ i) := fun j =>
      splitPerm l Y (T j) A.obj.U hT.1 hT.2.1 (w.1 ≫ D.π) (fun i => w.1 ≫ D.s j i) (fun i => w'.1 ≫ D.s j i)
        (fun i => by rw [Category.assoc, D.hs]) (fun i => by rw [Category.assoc, D.hs, hww])
        (split_point_generic D w.1 j) (by rw [hww]; exact split_point_generic D w'.1 j)
    choose e he hE using hperm
    obtain ⟨e₀, he₀, hs⟩ := lift_coi A.obj _ (coi_pi e he)
    obtain ⟨B, f, hdec, hf⟩ := decEx l A (∀ j, Equiv.Perm (Fin (T j).d)) e₀ he₀
    refine ⟨(⟨_, B, f⟩ : Fam A), hdec, fun τ => ?_⟩
    let ρ : A.obj.U →+* (B τ).obj.U := PAlg.mapU (f τ).hom
    have hρ : ρ (∏ j, e j (τ j)) = 1 := by
      rw [← hs τ]
      refine ((RL.expand_nat A.obj (B τ).obj (f τ).hom).2.2.1 (e₀ τ)).trans ?_
      rw [hf τ, map_one]
    have hρj : ∀ j, ρ (e j (τ j)) = 1 := by
      intro j
      have h1 := hρ
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), map_mul] at h1
      have h2 : ρ (e j (τ j)) * ρ (e j (τ j)) = ρ (e j (τ j)) := by
        rw [← map_mul, (he j).toOrthogonalIdempotents.idem (τ j)]
      calc ρ (e j (τ j)) = ρ (e j (τ j)) * (ρ (e j (τ j)) * _) := by rw [h1, mul_one]
        _ = _ := by rw [← mul_assoc, h2, h1]
    have key : ∀ j i, Spec.map (CommRingCat.ofHom ρ) ≫ w'.1 ≫ D.s j i =
        Spec.map (CommRingCat.ofHom ρ) ≫ w.1 ≫ D.s j (τ j i) := fun j i => hE j (τ j) _ ρ (hρj j) i
    have hstep : ∀ σ, (gAct κ D σ).app _ ((PX (D.π ≫ q) κ).map (f τ).hom w') =
        (gAct κ D (τ * σ)).app _ ((PX (D.π ≫ q) κ).map (f τ).hom w) := by
      intro σ
      refine Subtype.ext ?_
      change act D (RL.u_tf _).1 (Spec.map (CommRingCat.ofHom ρ) ≫ w'.1) σ =
        act D (RL.u_tf _).1 (Spec.map (CommRingCat.ofHom ρ) ≫ w.1) (τ * σ)
      refine act_eq D _ _ _ σ ?_ fun j i => ?_
      · rw [(act_spec D _ _ _).1, Category.assoc, Category.assoc, hww]
      · rw [(act_spec D _ _ _).2]
        simp only [Category.assoc]
        rw [key]
        rfl
    simp only [hstep]
    have hm := Multiset.map_univ_val_equiv (Equiv.mulLeft τ)
    conv_lhs => rw [← hm]
    rw [Multiset.map_map]
    rfl
end UpperTheory.Ru.crystallineComparison
