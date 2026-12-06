-- Prove2me | solution 1 for GlobalTheory.T.greenCuspidalCharsByRegularChars_proof
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:08:57.152934+00:00
-- url     : https://prove2.me/submissions/5cae8f8e-8234-406d-9369-bd0bf3f047da

import Mathlib
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GreenCuspidalCharsByRegularCharsProof
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_eb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GreenCuspidalCharsByRegularCharsProofStatement
import Theorems.hex_7f.hex_8d.Thm_GlobalTheory_GLq_CuspMultisetCount_degL_toList
import Theorems.hex_8d.hex_71.Thm_GlobalTheory_GLq_CuspMultisetCount_stdAddChar_ne_one
import Theorems.hex_9d.hex_23.Thm_GlobalTheory_GLq_GenericConstituent_ip_list_sum_right
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_GLq_GenericConstituent_ip_sum_count
import Theorems.hex_0b.hex_3d.Thm_GlobalTheory_GLq_GenericConstituent_isChar_of_isIrr
import Theorems.hex_eb.hex_12.Thm_GlobalTheory_GLq_GenericConstituent_wh_hcL_prod
import Theorems.hex_1d.hex_8d.Thm_GlobalTheory_GLq_GenericConstituent_wh_list_sum
import Theorems.hex_11.hex_ed.Thm_GlobalTheory_GLq_IpCuspProd_ip_hcL_cusp
import Theorems.hex_db.hex_3e.Thm_GlobalTheory_GLq_Label_ip_ne_zero_of_common
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_GLq_Label_isChar_of_isIrr
import Theorems.hex_69.hex_b1.Thm_GlobalTheory_GLq_irr_finite_and_finsum_zOf_eq_one
import Theorems.hex_a5.hex_a1.Thm_GlobalTheory_GreenRegularCharactersInertiaEigenvalues_factor_lab
import Theorems.hex_f9.hex_47.Thm_GlobalTheory_GreenRegularCharactersInertiaEigenvalues_family
import Theorems.hex_00.hex_77.Thm_GlobalTheory_GreenRegularCharactersInertiaEigenvalues_isPrimeLab_pos
import Theorems.hex_a6.hex_76.Thm_GlobalTheory_GreenRegularCharactersInertiaEigenvalues_prod_factors
import Theorems.hex_c8.hex_ec.Thm_GlobalTheory_T_classFunction_degree_eq_sum_derivatives
import Theorems.hex_50.hex_2c.Thm_GlobalTheory_T_exists_cuspidalCharacter_of_regularCharacter_GLn
import Theorems.hex_52.hex_dd.Thm_GlobalTheory_T_groupAlgebraTrace_idempotent_and_irreducible_degree
import Theorems.hex_9d.hex_3b.Thm_GlobalTheory_T_harishChandraRestrictionTwoBlock_cuspidal_eq_zero
import Theorems.hex_cc.hex_4e.Thm_GlobalTheory_T_ncard_generic_irreducible_characters_GLn_le
import Theorems.hex_82.hex_11.Thm_GlobalTheory_T_ncard_monic_natDegree_coeff_zero_ne_zero
import Theorems.hex_64.hex_f3.Thm_GlobalTheory_T_whittakerJacquetIdempotents_properties_primeField
import Theorems.hex_f1.hex_80.Thm_GlobalTheory_charDec
import Theorems.hex_12.hex_78.Thm_GlobalTheory_gl_list_product_perm_char
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.Generic
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.Generic
end
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.Generic
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.Generic
end
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.Generic
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.Generic
end
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.Generic
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.Generic
end
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
end
end
section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.whittakerDimension_pos_of_cuspidal_character : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (d : ℕ) (χ : Gn g d → ℂ), IsCusp χ → ∃ m : ℕ, 0 < m ∧ wh ψ χ = m := by
  first | exact @GlobalTheory.GLq.wh_cusp_pos | exact GlobalTheory.GLq.wh_cusp_pos | (intros; apply GlobalTheory.GLq.wh_cusp_pos <;> assumption)
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.GenericConstituent
variable {g : ℕ} [Fact g.Prime]
theorem exists_generic_constituent : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 →
    ∀ (L : List (Pc g)) (n : ℕ), degL L = n → (∀ p ∈ L, IsCusp p.2) →
      ∃ ρ : Gn g n → ℂ, IsIrr ρ ∧ wh ψ ρ ≠ 0 ∧ ip ρ (hcL L n) ≠ 0 := by
  intro g _ ψ hψ L n hn hL
  subst hn
  have hwh : wh ψ (hcL L (degL L)) ≠ 0 := by
    rw [wh_hcL_prod ψ hψ L hL]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨p, hp, h1⟩ := List.mem_map.1 h0
    obtain ⟨m, hm, hm'⟩ := GlobalTheory.T.whittakerDimension_pos_of_cuspidal_character g ψ hψ p.1 p.2 (hL p hp)
    rw [hm'] at h1
    have : m = 0 := by exact_mod_cast h1
    omega
  have hch : IsChar (hcL L (degL L)) :=
    (GlobalTheory.gl_list_product_perm_char g L L (degL L) rfl (fun q hq => isChar_of_isIrr (hL q hq).2.1)).1
  obtain ⟨Lρ, hirr, hsum⟩ := (GlobalTheory.charDec _ (hcL L (degL L))).1 hch
  have hex : ∃ ρ ∈ Lρ, wh ψ ρ ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply hwh
    rw [hsum, wh_list_sum]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hx
      exact hno ρ hρ
  obtain ⟨ρ, hρ, hwρ⟩ := hex
  refine ⟨ρ, hirr ρ hρ, hwρ, ?_⟩
  rw [hsum, ip_list_sum_right, ip_sum_count ρ (hirr ρ hρ) Lρ hirr]
  exact Nat.cast_ne_zero.2 (List.count_pos_iff.2 hρ).ne'
end GlobalTheory.GLq.GenericConstituent
end
end
section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_generic_constituent_harishChandra_cuspidal : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (L : List (Pc g)) (n : ℕ), degL L = n → (∀ p ∈ L, IsCusp p.2) → ∃ ρ : Gn g n → ℂ, IsIrr ρ ∧ wh ψ ρ ≠ 0 ∧ ip ρ (hcL L n) ≠ 0 := by
  first | exact @GlobalTheory.GLq.GenericConstituent.exists_generic_constituent | exact GlobalTheory.GLq.GenericConstituent.exists_generic_constituent | (intros; apply GlobalTheory.GLq.GenericConstituent.exists_generic_constituent <;> assumption)
end
section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLq.CuspMultisetCount
theorem card_le : ∀ (g : ℕ) [Fact g.Prime] (n : ℕ), 0 < n → ∀ S : Finset (Multiset (Pc g)),
    (∀ M ∈ S, (M.map fun p => p.1).sum = n ∧ ∀ p ∈ M, IsCusp p.2) → S.card ≤ g ^ n - g ^ (n - 1) := by
  intro g _ n hn S hS
  set ψ : AddChar (ZMod g) ℂ := ZMod.stdAddChar with hψdef
  have hψ : ψ ≠ 1 := stdAddChar_ne_one g
  have hdeg : ∀ M ∈ S, degL M.toList = n := fun M hM => (degL_toList M).trans (hS M hM).1
  have hcusp : ∀ M ∈ S, ∀ p ∈ M.toList, IsCusp p.2 := fun M hM p hp =>
    (hS M hM).2 p (Multiset.mem_toList.1 hp)
  have hchar : ∀ M ∈ S, IsChar (hcL M.toList n) := fun M hM =>
    (GlobalTheory.gl_list_product_perm_char g M.toList M.toList n (hdeg M hM).symm
      (fun p hp => Label.isChar_of_isIrr (hcusp M hM p hp).2.1)).1
  have key : ∀ M ∈ S, ∃ ρ : Gn g n → ℂ, IsIrr ρ ∧ wh ψ ρ ≠ 0 ∧ ip ρ (hcL M.toList n) ≠ 0 :=
    fun M hM => GlobalTheory.T.exists_generic_constituent_harishChandra_cuspidal g ψ hψ M.toList n (hdeg M hM) (hcusp M hM)
  choose! f hf using key
  have hfin : {ρ : Gn g n → ℂ | IsIrr ρ ∧ wh ψ ρ ≠ 0}.Finite :=
    (GlobalTheory.GLq.irr_finite_and_finsum_zOf_eq_one (Gn g n)).1.subset fun ρ h => h.1
  have hinj : Set.InjOn f (S : Set (Multiset (Pc g))) := by
    intro M hM M' hM' heq
    have h1 := (hf M hM).2.2
    have h2 := (hf M' hM').2.2
    rw [heq] at h1
    have hne := Label.ip_ne_zero_of_common (f M') _ _ (hf M' hM').1 (hchar M hM) (hchar M' hM') h1 h2
    have hp : M.toList.Perm M'.toList := by
      by_contra hnp
      exact hne ((GlobalTheory.GLq.IpCuspProd.ip_hcL_cusp g M.toList M'.toList n (hdeg M hM) (hdeg M' hM')
        (hcusp M hM) (hcusp M' hM')).1 hnp)
    rw [← Multiset.coe_toList M, ← Multiset.coe_toList M']
    exact Multiset.coe_eq_coe.2 hp
  calc S.card = (S : Set (Multiset (Pc g))).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ {ρ : Gn g n → ℂ | IsIrr ρ ∧ wh ψ ρ ≠ 0}.ncard :=
        Set.ncard_le_ncard_of_injOn f (fun M hM => ⟨(hf M hM).1, (hf M hM).2.1⟩) hinj hfin
    _ ≤ g ^ n - g ^ (n - 1) := GlobalTheory.T.ncard_generic_irreducible_characters_GLn_le g ψ hψ n hn
end GlobalTheory.GLq.CuspMultisetCount
end
section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.card_cuspidal_multisets_total_degree_le : ∀ (g : ℕ) [Fact g.Prime] (n : ℕ), 0 < n → ∀ S : Finset (Multiset (Pc g)), (∀ M ∈ S, (M.map fun p => p.1).sum = n ∧ ∀ p ∈ M, IsCusp p.2) → S.card ≤ g ^ n - g ^ (n - 1) := by
  first | exact @GlobalTheory.GLq.CuspMultisetCount.card_le | exact GlobalTheory.GLq.CuspMultisetCount.card_le | (intros; apply GlobalTheory.GLq.CuspMultisetCount.card_le <;> assumption)
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GreenRegularCharactersInertiaEigenvalues
variable {g : ℕ} [Fact g.Prime]
theorem count (d : ℕ) (hd : 0 < d) (Lf : ∀ e, (ZMod g)[X] → Gn g e → ℂ)
    (hc : ∀ e P, IsPrimeLab e P → IsCusp (Lf e P))
    (hi : ∀ e P P', IsPrimeLab e P → IsPrimeLab e P' → Lf e P = Lf e P' → P = P')
    (χ : Gn g d → ℂ) (hχ : IsCusp χ) (hne : ∀ P, IsPrimeLab d P → Lf d P ≠ χ) : False := by
  let s : Set (ZMod g)[X] := {P | IsPrimeLab P.natDegree P}
  let φ : (ZMod g)[X] → Pc g := fun P => ⟨P.natDegree, Lf P.natDegree P⟩
  have hinj : Set.InjOn φ s := by
    intro P hP P' hP' h
    have h1 : P.natDegree = P'.natDegree := congrArg Sigma.fst h
    have h2 : (⟨P'.natDegree, Lf P'.natDegree P'⟩ : Pc g) = ⟨P.natDegree, Lf P.natDegree P'⟩ := by rw [h1]
    have h3 : Lf P.natDegree P = Lf P.natDegree P' := sigma_mk_injective (h.trans h2)
    have hP'' : IsPrimeLab P.natDegree P' := by rw [h1]; exact hP'
    exact hi _ P P' hP hP'' h3
  let ψ : Pc g → (ZMod g)[X] := Function.invFunOn φ s
  have hleft : ∀ P ∈ s, ψ (φ P) = P := fun P hP => hinj.leftInvOn_invFunOn hP
  let T : Set (ZMod g)[X] := {f | f.Monic ∧ f.natDegree = d ∧ f.coeff 0 ≠ 0}
  obtain ⟨hcard, hfin⟩ := GlobalTheory.T.ncard_monic_natDegree_coeff_zero_ne_zero g d hd
  let F : (ZMod g)[X] → Multiset (Pc g) := fun f => (UniqueFactorizationMonoid.normalizedFactors f).map φ
  have hback : ∀ f ∈ T, (F f).map ψ = UniqueFactorizationMonoid.normalizedFactors f := by
    intro f hf
    simp only [F, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (UniqueFactorizationMonoid.normalizedFactors f)]
    exact Multiset.map_congr rfl (fun P hP => hleft P (factor_lab hf.2.2 P hP))
  have hFinj : Set.InjOn F T := by
    intro f hf f' hf' h
    have := congrArg (fun M => (M.map ψ).prod) h
    simp only [hback f hf, hback f' hf'] at this
    rwa [prod_factors hf.1 hf.2.2, prod_factors hf'.1 hf'.2.2] at this
  have hnot : ({⟨d, χ⟩} : Multiset (Pc g)) ∉ hfin.toFinset.image F := by
    intro hmem
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp hmem
    rw [Set.Finite.mem_toFinset] at hf
    have hnf := hback f hf
    rw [hfe, Multiset.map_singleton] at hnf
    have hPmem : ψ ⟨d, χ⟩ ∈ UniqueFactorizationMonoid.normalizedFactors f := by
      rw [← hnf]; exact Multiset.mem_singleton_self _
    have hPl := factor_lab hf.2.2 _ hPmem
    have hφ : φ (ψ ⟨d, χ⟩) = ⟨d, χ⟩ := by
      have := hfe
      simp only [F] at this
      rw [← hnf, Multiset.map_singleton, Multiset.singleton_inj] at this
      exact this
    set P := ψ ⟨d, χ⟩ with hPdef
    have hdeg : P.natDegree = d := congrArg Sigma.fst hφ
    have h2 : (⟨d, Lf d P⟩ : Pc g) = ⟨P.natDegree, Lf P.natDegree P⟩ := by rw [hdeg]
    have h3 : Lf d P = χ := sigma_mk_injective (h2.trans hφ)
    have hPl' : IsPrimeLab d P := by rw [← hdeg]; exact hPl
    exact hne P hPl' h3
  let S : Finset (Multiset (Pc g)) := insert {⟨d, χ⟩} (hfin.toFinset.image F)
  have hS : ∀ M ∈ S, (M.map fun p => p.1).sum = d ∧ ∀ p ∈ M, IsCusp p.2 := by
    intro M hM
    rcases Finset.mem_insert.mp hM with rfl | hM
    · refine ⟨by simp, ?_⟩
      intro p hp
      rw [Multiset.mem_singleton] at hp
      subst hp
      exact hχ
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hM
      rw [Set.Finite.mem_toFinset] at hf
      refine ⟨?_, ?_⟩
      · simp only [F, Multiset.map_map]
        have hdeg := natDegree_multiset_prod_of_monic (UniqueFactorizationMonoid.normalizedFactors f)
          (fun P hP => (factor_lab hf.2.2 P hP).1)
        rw [prod_factors hf.1 hf.2.2, hf.2.1] at hdeg
        rw [hdeg]
        rfl
      · intro p hp
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hp
        exact hc _ P (factor_lab hf.2.2 P hP)
  have hle := GlobalTheory.T.card_cuspidal_multisets_total_degree_le g d hd S hS
  have hcardS : S.card = g ^ d - g ^ (d - 1) + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn, ← hcard,
      Set.ncard_eq_toFinset_card T hfin]
    rw [Set.Finite.coe_toFinset]
    exact hFinj
  omega
end GlobalTheory.GreenRegularCharactersInertiaEigenvalues
end
end
section
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory.GreenRegularCharactersInertiaEigenvalues
theorem GlobalTheory.greenRegularCharacters_holds : GreenRegularCharacters := by
  intro g _ d hd K _ _ hK
  obtain ⟨τ, hτ1, hτ2⟩ := GlobalTheory.T.exists_cuspidalCharacter_of_regularCharacter_GLn g d hd K hK
  refine ⟨τ, hτ1, hτ2, ?_⟩
  have hex : ∀ e, ∃ L : (ZMod g)[X] → Gn g e → ℂ,
      (∀ P, IsPrimeLab e P → IsCusp (L P)) ∧
      (∀ P P', IsPrimeLab e P → IsPrimeLab e P' → L P = L P' → P = P') ∧
      (∀ _ : e = d, ∀ P, IsPrimeLab e P → ∃ θ, IsRegularChar g d θ ∧ (⟨e, L P⟩ : Pc g) = ⟨d, τ θ⟩) := by
    intro e
    by_cases hed : e = d
    · subst hed
      obtain ⟨L, hL1, hL2⟩ := family g e hd K hK τ (fun θ hθ => (hτ1 θ hθ).1) hτ2
      refine ⟨L, fun P hP => (hL1 P hP).1, hL2, fun _ P hP => ?_⟩
      obtain ⟨θ, hθ, he⟩ := (hL1 P hP).2
      exact ⟨θ, hθ, by rw [he]⟩
    · by_cases he0 : e = 0
      · refine ⟨fun _ _ => 0, fun P hP => absurd (isPrimeLab_pos hP) (by omega),
          fun P _ hP _ _ => absurd (isPrimeLab_pos hP) (by omega), fun h => absurd h hed⟩
      · have hpos : 0 < e := Nat.pos_of_ne_zero he0
        obtain ⟨τ', hτ'1, hτ'2⟩ := GlobalTheory.T.exists_cuspidalCharacter_of_regularCharacter_GLn g e hpos (GaloisField g e) (GaloisField.finrank g he0)
        obtain ⟨L, hL1, hL2⟩ := family g e hpos (GaloisField g e) (GaloisField.finrank g he0) τ'
          (fun θ hθ => (hτ'1 θ hθ).1) hτ'2
        exact ⟨L, fun P hP => (hL1 P hP).1, hL2, fun h => absurd h hed⟩
  choose Lf hc hi hdd using hex
  intro χ hχ
  by_contra hno
  push_neg at hno
  refine count d hd Lf hc hi χ hχ ?_
  intro P hP heq
  obtain ⟨θ, hθ, hs⟩ := hdd d rfl P hP
  have : Lf d P = τ θ := sigma_mk_injective hs
  exact hno θ hθ (heq ▸ this)
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.GreenRegularCharacters := by
  first | exact @GlobalTheory.greenRegularCharacters_holds | exact GlobalTheory.greenRegularCharacters_holds | (intros; apply GlobalTheory.greenRegularCharacters_holds <;> assumption)
