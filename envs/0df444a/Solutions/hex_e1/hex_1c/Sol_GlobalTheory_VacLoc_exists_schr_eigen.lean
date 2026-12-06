-- Prove2me | solution 1 for GlobalTheory.VacLoc.exists_schr_eigen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:53:01.978086+00:00
-- url     : https://prove2.me/submissions/94898360-dac3-46c0-802b-166f5185d3f1

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_71.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantHeisenbergLatticeVacuumFunction
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_8c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharacterCocycleTrivialNearZeroStatement
import Definitions.hex_01.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSymplecticAnnihilatorLocalFieldStatement
import Definitions.hex_a2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzBruhatSchroedingerFixedLocalFieldStatement
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlaceStatement
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers
import Theorems.hex_f5.hex_77.Thm_GlobalTheory_HeisLatVac_lc_exists_open_ker
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_T_continuous_character_cocycle_trivial_near_zero
import Theorems.hex_8a.hex_33.Thm_GlobalTheory_T_exists_schwartzBruhat_schroedingerFixed_localField
import Theorems.hex_a1.hex_4b.Thm_GlobalTheory_T_exists_subgroup_symplecticAnnihilator_localField
import Theorems.hex_cd.hex_57.Thm_GlobalTheory_T_schroedinger_mem_schwartzBruhat_finitePlace
import Theorems.hex_fa.hex_55.Thm_GlobalTheory_VacLoc_avg_fixed
import Theorems.hex_a6.hex_63.Thm_GlobalTheory_VacLoc_exists_twisted_sum_ne_zero
import Theorems.hex_18.hex_7b.Thm_GlobalTheory_VacLoc_schr_comm
import Theorems.hex_6b.hex_ed.Thm_GlobalTheory_VacLoc_schr_neg_schr
import Theorems.hex_fe.hex_8f.Thm_GlobalTheory_WeilM_schr_schr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ alpha beta Num skewGram blk conjU)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.VacLoc
open GlobalTheory.WeilM
set_option maxHeartbeats 1000000
theorem solution : ∀ {F : Type} [Field F] [NumberField F] (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (ψ : AddChar (Fv F v) ℂ), Continuous ψ → ψ ≠ 1 →
    ∀ {κ M : Type} [Fintype κ] [Fintype M] (u : M → (κ → Fv F v) × (κ → Fv F v))
      (χ : (M → v.adicCompletionIntegers F) → ℂ), Continuous χ →
      (∀ a : M → v.adicCompletionIntegers F, ∑ m, (a m : Fv F v) • u m = 0 → χ a = 1) →
      (∀ a b : M → v.adicCompletionIntegers F, χ (a + b) = χ a * χ b *
        ψ (-(⅟(2 : Fv F v) * ((∑ m, (a m : Fv F v) • u m).1 ⬝ᵥ (∑ m, (b m : Fv F v) • u m).2 -
          (∑ m, (b m : Fv F v) • u m).1 ⬝ᵥ (∑ m, (a m : Fv F v) • u m).2)))) →
      ∃ φ ∈ GlobalTheory.WeilM.SB (κ → Fv F v), φ ≠ 0 ∧
        ∀ a : M → v.adicCompletionIntegers F, GlobalTheory.WeilM.schr ψ (∑ m, (a m : Fv F v) • u m) φ = χ a • φ := by
  intro F _ _ v ψ hψc hψ1 κ M _ _ u χ hχc hker hco
  haveI := GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F v
  let lamH : (M → v.adicCompletionIntegers F) →+ (κ → Fv F v) × (κ → Fv F v) :=
    { toFun := fun a => ∑ m, (a m : Fv F v) • u m
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib] }
  have hlamc : Continuous lamH := by
    show Continuous fun a : M → v.adicCompletionIntegers F => ∑ m, (a m : Fv F v) • u m
    exact continuous_finset_sum _ fun m _ => by fun_prop
  have hχ0 : χ 0 = 1 := hker 0 (by simp)
  have hco' : ∀ a b, χ (a + b) = χ a * χ b *
      (ψ (⅟(2 : Fv F v) * ((lamH a).1 ⬝ᵥ (lamH b).2 - (lamH b).1 ⬝ᵥ (lamH a).2)))⁻¹ := fun a b => by
    rw [← AddChar.map_neg_eq_inv]; exact hco a b
  have hχne : ∀ a, χ a ≠ 0 := by
    intro a h
    have := hco a (-a)
    rw [add_neg_cancel, hχ0, h, zero_mul, zero_mul] at this
    exact one_ne_zero this

  let ε : (κ → Fv F v) × (κ → Fv F v) → (κ → Fv F v) × (κ → Fv F v) → ℂ :=
    fun x y => ψ (-(⅟(2 : Fv F v) * (x.1 ⬝ᵥ y.2 - y.1 ⬝ᵥ x.2)))
  have hε0 : ∀ x, ε x 0 = 1 := fun x => by simp [ε]
  obtain ⟨U₀, hU₀⟩ := GlobalTheory.HeisLatVac.lc_exists_open_ker ψ hψc
  have hεN : ∃ N ∈ nhds (0 : (κ → Fv F v) × (κ → Fv F v)), ∀ x ∈ N, ∀ y ∈ N, ε x y = 1 := by
    have hcont : Continuous fun p : ((κ → Fv F v) × (κ → Fv F v)) × ((κ → Fv F v) × (κ → Fv F v)) =>
        -(⅟(2 : Fv F v) * (p.1.1 ⬝ᵥ p.2.2 - p.2.1 ⬝ᵥ p.1.2)) :=
      (continuous_const.mul ((continuous_fst.fst.dotProduct continuous_snd.snd).sub
        (continuous_snd.fst.dotProduct continuous_fst.snd))).neg
    have hmem := (U₀.isOpen.preimage hcont).mem_nhds (x := ((0 : (κ → Fv F v) × (κ → Fv F v)), (0 : (κ → Fv F v) × (κ → Fv F v)))) (by simp)
    rw [nhds_prod_eq] at hmem
    obtain ⟨N, hN, hNN⟩ := Filter.mem_prod_self_iff.mp hmem
    refine ⟨N, hN, fun x hx y hy => ?_⟩
    have h1 := hNN (Set.mk_mem_prod hx hy)
    rw [Set.mem_preimage] at h1
    exact hU₀ _ h1
  obtain ⟨U, hU, hUχ⟩ := GlobalTheory.T.continuous_character_cocycle_trivial_near_zero lamH hlamc ε hεN hε0 χ hχc (fun a h => hker a h) (fun a b => hco a b)
  obtain ⟨φ₁, hφ₁SB, hφ₁0, U', hU', hU'φ⟩ := GlobalTheory.T.exists_schwartzBruhat_schroedingerFixed_localField v ψ hψc (κ := κ)
  obtain ⟨Y, hYsep, N', hN', hN'Y⟩ := GlobalTheory.T.exists_subgroup_symplecticAnnihilator_localField v ψ hψc hψ1 (U ∩ U') (Filter.inter_mem hU hU')

  let β : (κ → Fv F v) × (κ → Fv F v) → (κ → Fv F v) × (κ → Fv F v) → ℂ :=
    fun w' w => ψ (w'.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ w'.2)
  have hβadd : ∀ w₁ w₂ w, β (w₁ + w₂) w = β w₁ w * β w₂ w := by
    intro w₁ w₂ w
    simp only [β, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, ← AddChar.map_add_eq_mul]
    congr 1; ring
  have hβadd' : ∀ w' w₁ w₂, β w' (w₁ + w₂) = β w' w₁ * β w' w₂ := by
    intro w' w₁ w₂
    simp only [β, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, ← AddChar.map_add_eq_mul]
    congr 1; ring
  have hβ0 : ∀ w, β 0 w = 1 := fun w => by simp [β]
  let Ks : AddSubgroup (M → v.adicCompletionIntegers F) :=
    { carrier := {a | ∀ w ∈ Y, β (lamH a) w = 1}
      zero_mem' := fun w _ => by rw [map_zero]; exact hβ0 w
      add_mem' := fun {a b} ha hb w hw => by rw [map_add, hβadd, ha w hw, hb w hw, one_mul]
      neg_mem' := fun {a} ha w hw => by
        have := hβadd (lamH a) (-(lamH a)) w
        rw [add_neg_cancel, ha w hw, one_mul, hβ0] at this
        show β (lamH (-a)) w = 1
        rw [map_neg]; exact this.symm }
  have hKs : ∀ a, a ∈ Ks ↔ ∀ w ∈ Y, β (lamH a) w = 1 := fun a => Iff.rfl
  have hKsopen : IsOpen (Ks : Set (M → v.adicCompletionIntegers F)) := by
    refine AddSubgroup.isOpen_of_mem_nhds Ks (g := 0) ?_
    have : lamH ⁻¹' N' ∈ nhds (0 : M → v.adicCompletionIntegers F) :=
      hlamc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hN')
    exact Filter.mem_of_superset this fun a ha w hw => hN'Y _ ha w hw
  haveI : Finite ((M → v.adicCompletionIntegers F) ⧸ Ks) := AddSubgroup.quotient_finite_of_isOpen Ks hKsopen
  letI : Fintype ((M → v.adicCompletionIntegers F) ⧸ Ks) := Fintype.ofFinite _
  have hKsUU : ∀ a ∈ Ks, lamH a ∈ U ∩ U' := fun a ha => hYsep _ ha

  let πL : (M → v.adicCompletionIntegers F) → ((κ → Fv F v) → ℂ) →ₗ[ℂ] ((κ → Fv F v) → ℂ) :=
    fun a => (χ a)⁻¹ • schrL ψ (lamH a)
  have hπ : ∀ a φ, πL a φ = (χ a)⁻¹ • schr ψ (lamH a) φ := fun _ _ => rfl
  have hlin : ∀ (w : (κ → Fv F v) × (κ → Fv F v)) (c : ℂ) (f : (κ → Fv F v) → ℂ),
      schr ψ w (c • f) = c • schr ψ w f := fun w c f => (schrL ψ w).map_smul c f
  have hπmul : ∀ a b φ, πL (a + b) φ = πL a (πL b φ) := by
    intro a b φ
    rw [hπ, hπ, hπ, hlin, schr_schr, smul_smul, smul_smul, map_add]
    congr 1
    rw [hco' a b, mul_inv, mul_inv, inv_inv]
  have hconj : ∀ a (w : (κ → Fv F v) × (κ → Fv F v)) φ,
      πL a (schr ψ w φ) = schr ψ w (β (lamH a) w • πL a φ) := by
    intro a w φ
    rw [hπ, hπ, schr_comm ψ (lamH a) w φ, hlin, hlin, smul_comm]
  have hπK : ∀ k ∈ Ks, πL k φ₁ = φ₁ := by
    intro k hk
    rw [hπ, hUχ k (hKsUU k hk).1, hU'φ _ (hKsUU k hk).2, inv_one, one_smul]

  have hper : ∀ {γ : Type} (f : (M → v.adicCompletionIntegers F) → γ),
      (∀ a, ∀ h ∈ Ks, f (a + h) = f a) → ∀ a : M → v.adicCompletionIntegers F, f (Quotient.out (a : (M → v.adicCompletionIntegers F) ⧸ Ks)) = f a := by
    intro γ f hf a
    have h : -a + Quotient.out (a : (M → v.adicCompletionIntegers F) ⧸ Ks) ∈ Ks :=
      QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (a : (M → v.adicCompletionIntegers F) ⧸ Ks)).symm
    rw [show Quotient.out (a : (M → v.adicCompletionIntegers F) ⧸ Ks) =
      a + (-a + Quotient.out (a : (M → v.adicCompletionIntegers F) ⧸ Ks)) by abel]
    exact hf a _ h
  have hβper : ∀ w ∈ Y, ∀ a, ∀ h ∈ Ks, β (lamH (a + h)) w = β (lamH a) w := by
    intro w hw a h hh
    rw [map_add, hβadd, (hKs h).mp hh w hw, mul_one]
  have hout0 : Quotient.out (0 : (M → v.adicCompletionIntegers F) ⧸ Ks) ∈ Ks :=
    (QuotientAddGroup.eq_zero_iff _).mp (QuotientAddGroup.out_eq' 0)
  let θ : Y → AddChar ((M → v.adicCompletionIntegers F) ⧸ Ks) ℂ := fun w =>
    { toFun := fun q => β (lamH (Quotient.out q)) w
      map_zero_eq_one' := (hKs _).mp hout0 w w.2
      map_add_eq_mul' := by
        intro q q'
        induction q using QuotientAddGroup.induction_on with | H a => ?_
        induction q' using QuotientAddGroup.induction_on with | H b => ?_
        rw [← QuotientAddGroup.mk_add, hper (fun a => β (lamH a) w) (hβper w w.2),
          hper (fun a => β (lamH a) w) (hβper w w.2), hper (fun a => β (lamH a) w) (hβper w w.2), map_add, hβadd] }
  have hθ : ∀ w q, θ w q = β (lamH (Quotient.out q)) w := fun _ _ => rfl
  have hθadd : ∀ w w', θ (w + w') = θ w * θ w' := by
    intro w w'
    ext q
    rw [AddChar.mul_apply, hθ, hθ, hθ, AddSubgroup.coe_add, hβadd']
  have hθsep : ∀ q, (∀ w, θ w q = 1) → q = 0 := by
    intro q hq
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    refine (QuotientAddGroup.eq_zero_iff a).mpr ((hKs a).mpr fun w hw => ?_)
    have := hq ⟨w, hw⟩
    rwa [hθ, hper (fun a => β (lamH a) w) (hβper w hw)] at this
  let c : (M → v.adicCompletionIntegers F) ⧸ Ks → ((κ → Fv F v) → ℂ) := fun q => πL (Quotient.out q) φ₁
  have hc0 : c 0 ≠ 0 := by
    show πL (Quotient.out (0 : (M → v.adicCompletionIntegers F) ⧸ Ks)) φ₁ ≠ 0
    rw [hπK _ hout0]; exact hφ₁0
  obtain ⟨w₀, hw₀⟩ := exists_twisted_sum_ne_zero θ hθadd hθsep c hc0
  have hx₀ : ∀ h ∈ Ks, πL h (schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁) = schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁ := by
    intro h hh
    rw [hconj, hπK h hh, (hKs h).mp hh w₀ w₀.2, one_smul]
  have hsum : schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) (∑ q, θ w₀ q • c q) =
      ∑ q : (M → v.adicCompletionIntegers F) ⧸ Ks, πL (Quotient.out q) (schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁) := by
    rw [show schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) (∑ q, θ w₀ q • c q) =
      ∑ q, schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) (θ w₀ q • c q) from map_sum (schrL ψ (w₀ : (κ → Fv F v) × (κ → Fv F v))) _ _]
    exact Finset.sum_congr rfl fun q _ => (hconj _ _ _).symm
  refine ⟨∑ q : (M → v.adicCompletionIntegers F) ⧸ Ks, πL (Quotient.out q) (schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁),
    ?_, ?_, fun a => ?_⟩
  · refine Submodule.sum_mem _ fun q _ => ?_
    rw [hπ]
    exact Submodule.smul_mem _ _ (GlobalTheory.T.schroedinger_mem_schwartzBruhat_finitePlace v ψ hψc _ _ (GlobalTheory.T.schroedinger_mem_schwartzBruhat_finitePlace v ψ hψc _ _ hφ₁SB))
  · rw [← hsum]
    intro h0
    apply hw₀
    have := congrArg (schr ψ (-(w₀ : (κ → Fv F v) × (κ → Fv F v)))) h0
    rw [schr_neg_schr] at this
    rw [this]
    exact (schrL ψ (-(w₀ : (κ → Fv F v) × (κ → Fv F v)))).map_zero
  · have hinv := avg_fixed Ks πL hπmul _ hx₀ a
    rw [hπ] at hinv
    show schr ψ (lamH a) _ = χ a • _
    calc schr ψ (lamH a) _ = χ a • ((χ a)⁻¹ • schr ψ (lamH a) (∑ q : (M → v.adicCompletionIntegers F) ⧸ Ks,
          πL (Quotient.out q) (schr ψ (w₀ : (κ → Fv F v) × (κ → Fv F v)) φ₁))) := by
          rw [smul_smul, mul_inv_cancel₀ (hχne a), one_smul]
      _ = _ := by rw [hinv]
