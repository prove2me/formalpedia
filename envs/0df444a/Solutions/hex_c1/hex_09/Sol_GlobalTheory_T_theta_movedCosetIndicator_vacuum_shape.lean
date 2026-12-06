-- Prove2me | solution 1 for GlobalTheory.T.theta_movedCosetIndicator_vacuum_shape
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:31:40.185796+00:00
-- url     : https://prove2.me/submissions/83ec1877-ac1a-4cdf-acfc-3b4d1ee27e77

import Mathlib
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Theorems.hex_13.hex_da.Thm_GlobalTheory_MomT_CocInt_coc_add_left
import Theorems.hex_6d.hex_09.Thm_GlobalTheory_MomT_CocInt_coc_int
import Theorems.hex_bd.hex_dc.Thm_GlobalTheory_MomT_CocInt_coc_zero_left
import Theorems.hex_01.hex_51.Thm_GlobalTheory_MomT_CocInt_hv_smul
import Theorems.hex_02.hex_0b.Thm_GlobalTheory_MomT_CocInt_mem_per_iff
import Theorems.hex_78.hex_9a.Thm_GlobalTheory_MomT_ThShape_Wx_mul
import Theorems.hex_54.hex_83.Thm_GlobalTheory_MomT_ThShape_Wx_sum
import Theorems.hex_20.hex_ca.Thm_GlobalTheory_MomT_ThShape_coc_neg_sub
import Theorems.hex_6b.hex_e1.Thm_GlobalTheory_MomT_ThShape_embH_injective
import Theorems.hex_92.hex_b7.Thm_GlobalTheory_MomT_ThShape_hatS_ind
import Theorems.hex_20.hex_e6.Thm_GlobalTheory_MomT_ThShape_loc_index_ne_zero
import Theorems.hex_d8.hex_e8.Thm_GlobalTheory_MomT_ThShape_mem_loc_self
import Theorems.hex_4d.hex_b0.Thm_GlobalTheory_MomT_ThShape_mem_of_inv_smul
import Theorems.hex_55.hex_d1.Thm_GlobalTheory_MomT_ThShape_mem_twO
import Theorems.hex_32.hex_7b.Thm_GlobalTheory_MomT_ThShape_nat_smul_mem
import Theorems.hex_ae.hex_4e.Thm_GlobalTheory_MomT_ThShape_relIndex_dvd_of_le
import Theorems.hex_d2.hex_08.Thm_GlobalTheory_MomT_ThShape_repsOf_spec
import Theorems.hex_53.hex_1d.Thm_GlobalTheory_MomT_ThShape_reps_map
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_MomT_ThShape_reps_shift
import Theorems.hex_7a.hex_1c.Thm_GlobalTheory_MomT_ThShape_sum_reps_eq
import Theorems.hex_1c.hex_f4.Thm_GlobalTheory_RepsMod_reps_facts
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_T_per_relIndex_ne_zero_and_mem_locP_iff
import Theorems.hex_1a.hex_c9.Thm_GlobalTheory_T_weylHeisenbergOperator_calculus_rational
import Theorems.hex_24.hex_b4.Thm_P2M_GlobalTheory_MomT_ThShape_conjP_conjP__2dc8c639a563
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.CocInt
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem cocycle_integral : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), X.Ok → A.δ ≠ 0 → LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N' → (∀ (r : X.E) (x y : HomE X.E a b), coc A (r • x) y = coc A x (star r • y) ∧ imH A (r • x) y = imH A x (star r • y)) ∧ (∀ x : HomE X.E a b, x ∈ per A N N' ↔ ∀ y ∈ per A N N', ∃ n : ℤ, imH A x y = n) ∧ ∀ x y : HomE X.E a b, (∀ Q : HeightOneSpectrum (𝓞 X.E), ∃ k : X.E, k ≠ 0 ∧ k⁻¹ • x ∈ localization₂ Q.asIdeal (per A N N') ∧ star k • y ∈ localization₂ (conjPrime₂ Q).asIdeal (per A N N')) → ∃ n : ℤ, coc A x y = n := by
  intro X A a b N N' hX hδ hL
  have h1 : ∀ (r : X.E) (x y : HomE X.E a b), coc A (r • x) y = coc A x (star r • y) ∧ imH A (r • x) y = imH A x (star r • y) := by
    intro r x y
    simp only [coc, imH, altE, hv_smul A hX, and_self]
  refine ⟨h1, mem_per_iff A hX hδ hL, fun x y h => ?_⟩
  let I : Ideal (𝓞 X.E) :=
    { carrier := {r | ∀ s : 𝓞 X.E, ∃ n : ℤ, coc A ((s * r) • x) y = n}
      zero_mem' := fun s => ⟨0, by simp [coc_zero_left]⟩
      add_mem' := fun {r r'} hr hr' s => by
        obtain ⟨n, hn⟩ := hr s
        obtain ⟨m, hm⟩ := hr' s
        exact ⟨n + m, by rw [mul_add, add_smul, coc_add_left, hn, hm, Int.cast_add]⟩
      smul_mem' := fun c r hr s => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hr _ }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let Q : HeightOneSpectrum (𝓞 X.E) :=
      ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField X.E)⟩
    obtain ⟨k, hk, hx, hy⟩ := h Q
    obtain ⟨u, hu, hx⟩ := (mem_locP _ _ _).1 hx
    obtain ⟨v, hv, hy⟩ := (mem_locP _ _ _).1 hy
    have hmem : u * cO X.E v ∈ I := by
      intro s
      obtain ⟨n, hn⟩ := coc_int A hX hδ hL (Submodule.smul_mem _ s hx) hy
      refine ⟨n, ?_⟩
      rw [← hn]
      have e1 : (s * (u * cO X.E v)) • x = (star (algebraMap (𝓞 X.E) X.E v) * k) • (s • u • k⁻¹ • x) := by
        rw [← algebraMap_smul X.E s, ← algebraMap_smul X.E u, ← algebraMap_smul X.E (s * _), smul_smul, smul_smul, smul_smul,
          map_mul, map_mul, algebraMap_cO]
        congr 1
        field_simp
      rw [e1, (h1 _ _ _).1, star_mul', star_star, mul_smul, algebraMap_smul]
    rcases hM.isPrime.mem_or_mem (hle hmem) with h' | h'
    · exact hu h'
    · exact hv h'
  have : (1 : 𝓞 X.E) ∈ I := hI ▸ Submodule.mem_top
  simpa using this 1
end GlobalTheory.MomT.CocInt
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.heisenbergCocycleForm_integral_selfDual : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), X.Ok → A.δ ≠ 0 → LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N' → (∀ (r : X.E) (x y : HomE X.E a b), coc A (r • x) y = coc A x (star r • y) ∧ imH A (r • x) y = imH A x (star r • y)) ∧ (∀ x : HomE X.E a b, x ∈ per A N N' ↔ ∀ y ∈ per A N N', ∃ n : ℤ, imH A x y = n) ∧ ∀ x y : HomE X.E a b, (∀ Q : HeightOneSpectrum (𝓞 X.E), ∃ k : X.E, k ≠ 0 ∧ k⁻¹ • x ∈ localization₂ Q.asIdeal (per A N N') ∧ star k • y ∈ localization₂ (conjPrime₂ Q).asIdeal (per A N N')) → ∃ n : ℤ, coc A x y = n := by
  first | exact @GlobalTheory.MomT.CocInt.cocycle_integral | exact GlobalTheory.MomT.CocInt.cocycle_integral | (intros; apply GlobalTheory.MomT.CocInt.cocycle_integral <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem coc_int_twO (hX : X.Ok) (hδ : A.δ ≠ 0) (hL : LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N') {c : ℕ} (hc : 0 < c)
    {e : HeightOneSpectrum (𝓞 X.E) → ℤ} (he : ∀ Q, e (conjPrime₂ Q) = -e Q) {x y : HomE X.E a b}
    (hx : x ∈ twist₂ (per A N N') c e) (hy : y ∈ twist₂ (per A N N') c e) : ∃ n : ℤ, coc A x y = n := by
  refine (GlobalTheory.T.heisenbergCocycleForm_integral_selfDual X A a b N N' hX hδ hL).2.2 x y fun Q => ⟨(c : X.E) ^ e Q, zpow_ne_zero _ (Nat.cast_ne_zero.2 hc.ne'),
    (mem_twO _ _ _ _).1 hx Q, ?_⟩
  have := (mem_twO _ _ _ _).1 hy (conjPrime₂ Q)
  rwa [he, zpow_neg, inv_inv, ← star_natCast (R := X.E) c, ← star_zpow₀] at this
end Main
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Loc
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
variable [StarRing E]
theorem expS_cases (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : ∀ P ∈ S, conjPrime₂ P ∉ S) (Q : HeightOneSpectrum (𝓞 E)) :
    (Q ∈ S ∧ expS S Q = 1 ∧ expS S (conjPrime₂ Q) = -1) ∨ (conjPrime₂ Q ∈ S ∧ expS S Q = -1 ∧ expS S (conjPrime₂ Q) = 1) ∨
      (expS S Q = 0 ∧ expS S (conjPrime₂ Q) = 0) := by
  by_cases h : Q ∈ S
  · left; simp [expS, h, hS Q h, conjP_conjP']
  · by_cases h' : conjPrime₂ Q ∈ S
    · right; left; simp [expS, h, h']
    · right; right; simp [expS, h, h', conjP_conjP']
end Loc
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem expS_conj (hS : ∀ P ∈ S, conjPrime₂ P ∉ S) (Q : HeightOneSpectrum (𝓞 X.E)) : expS S (conjPrime₂ Q) = -expS S Q := by
  rcases expS_cases S hS Q with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
end Main
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem two_lifts (hX : X.Ok) (hδ : A.δ ≠ 0) (hL : LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N') (hS : ∀ P ∈ S, conjPrime₂ P ∉ S)
    {c c' D : ℕ} (hc : 0 < c) (hc' : 0 < c') (hD : 0 < D) {s t : HomE X.E a b}
    (hs : s ∈ halfAO S (per A N N') c') (ht : t ∈ halfAO S (per A N N') D)
    (h : ∀ P ∈ S, (c : X.E)⁻¹ • (t - s) ∈ localization₂ P.asIdeal (per A N N')) :
    t - s ∈ halfBO S (per A N N') c ∧ ∃ n : ℤ, coc A (-t) (t - s) = n := by
  have hs' := (mem_twO _ _ _ _).1 hs
  have ht' := (mem_twO _ _ _ _).1 ht
  constructor
  · refine (mem_twO _ _ _ _).2 fun Q => ?_
    have h1 := hs' Q
    have h2 := ht' Q
    rcases expS_cases S hS Q with ⟨hQ, e1, -⟩ | ⟨-, e1, -⟩ | ⟨e1, -⟩
    · rw [e1, zpow_one]; exact h Q hQ
    · rw [e1, neg_neg, zpow_one] at h1 h2
      rw [e1, zpow_neg, inv_inv, zpow_one]
      exact nat_smul_mem (sub_mem (mem_of_inv_smul hD h2) (mem_of_inv_smul hc' h1)) c
    · rw [e1, neg_zero, zpow_zero] at h1 h2
      rw [e1, zpow_zero, smul_sub]
      exact sub_mem h2 h1
  · obtain ⟨n₁, h₁⟩ := coc_int_twO A hX hδ hL hD (fun Q => by rw [expS_conj hS]) ht ht
    obtain ⟨n₂, h₂⟩ : ∃ n : ℤ, coc A t s = n := by
      refine (GlobalTheory.T.heisenbergCocycleForm_integral_selfDual X A a b N N' hX hδ hL).2.2 t s fun Q => ?_
      have h1 := hs' Q
      have h2 := ht' Q
      have h3 := hs' (conjPrime₂ Q)
      have h4 := ht' (conjPrime₂ Q)
      rcases expS_cases S hS Q with ⟨hQ, e1, e2⟩ | ⟨hQ, e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, zpow_neg, inv_inv, zpow_one] at h1
        rw [e2, neg_neg, zpow_one] at h3
        refine ⟨(c' : X.E)⁻¹, inv_ne_zero (Nat.cast_ne_zero.2 hc'.ne'), ?_, ?_⟩
        · have := add_mem h1 (nat_smul_mem (mem_of_inv_smul hc (h Q hQ)) c')
          rwa [← smul_add, add_sub_cancel, ← inv_inv (c' : X.E)] at this
        · rwa [star_inv₀, star_natCast]
      · rw [e1, neg_neg, zpow_one] at h2
        rw [e2, zpow_neg, inv_inv, zpow_one] at h4
        refine ⟨(D : X.E), Nat.cast_ne_zero.2 hD.ne', h2, ?_⟩
        have := sub_mem h4 (nat_smul_mem (mem_of_inv_smul hc (h _ hQ)) D)
        rwa [← smul_sub, sub_sub_cancel, ← star_natCast (R := X.E) D] at this
      · rw [e1, neg_zero, zpow_zero] at h2
        rw [e2, neg_zero, zpow_zero, inv_one] at h3
        exact ⟨1, one_ne_zero, h2, by rwa [star_one]⟩
    exact ⟨n₂ - n₁, by rw [coc_neg_sub, h₁, h₂]; push_cast; ring⟩
end Main
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
theorem volC_pos (hFG : A.AA.FG) (hAA : A.AA ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 X.E))) {N : Submodule (𝓞 X.E) (Sp X.E a)}
    {N' : Submodule (𝓞 X.E) (Sp X.E b)} (hN : IsSdLat N) (hN' : IsSdLat N') : 0 < volC A.AA S N N' := by
  have s1 : IsSdLat (Formalism.L2.Col.stdLat X.E a) := ⟨stdLat_lattice, stdLat_unimodular⟩
  have s2 : IsSdLat (Formalism.L2.Col.stdLat X.E b) := ⟨stdLat_lattice, stdLat_unimodular⟩
  refine Finset.prod_pos fun P _ => div_pos ?_ ?_
  · exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (loc_index_ne_zero A hFG hAA hN hN' s1 s2 P))
  · exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (loc_index_ne_zero A hFG hAA s1 s2 hN hN' P))
end Main
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem thInd_shape : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S : Finset (HeightOneSpectrum (𝓞 X.E))) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (cA c : ℕ), X.Ok → A.LaHyp a b S → A.AA ≠ ⊥ → IsSdLat N → IsSdLat N' → 0 < cA → 0 < c → ∃ n : ℕ, n ≠ 0 ∧ n ∣ (halfBO S (per A N N') c).toAddSubgroup.relIndex (per A N N').toAddSubgroup ∧ ∀ x ∈ divLat cA (homAt S N N'), ∀ t ∈ halfAO S (per A N N') (cA * c), t - x ∈ mulLat c (homAt S N N') → ∀ R : Finset (HomE X.E a b), IsReps (per A N N').toAddSubgroup (halfBO S (per A N N') c).toAddSubgroup R → A.thInd S N N' c x = fun z => (n : ℂ)⁻¹ * Wx A (-t) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) z := by
  intro X A a b S N N' cA c hX ⟨hδ, hT, hS, hU, hFG, hLa⟩ hAA hN hN' hcA hc
  obtain ⟨hfix, hL⟩ := hLa N N' hN hN'
  obtain ⟨-, -, hidx, hloc⟩ := GlobalTheory.T.per_relIndex_ne_zero_and_mem_locP_iff X A a b N N' hFG hAA hN hN'
  have hinj := embH_injective A (a := a) (b := b) hδ hT
  have hc0 : (c : X.E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hBB : ∀ x ∈ halfBO S (per A N N') c, ∀ y ∈ halfBO S (per A N N') c, ∃ n : ℤ, coc A x y = n :=
    fun x hx y hy => coc_int_twO A hX hδ hL hc (expS_conj hS) hx hy

  have hBM : (halfBO S (per A N N') c).toAddSubgroup.relIndex (per A N N').toAddSubgroup ≠ 0 := by
    intro h0
    refine hidx (c : 𝓞 X.E) (Nat.cast_ne_zero.2 hc.ne') (AddSubgroup.relIndex_eq_zero_of_le_left ?_ h0)
    rintro _ ⟨m, hm, rfl⟩
    refine (mem_twO _ _ _ _).2 fun Q => mem_loc_self Q ?_
    change _ • (((c : 𝓞 X.E) : X.E) • m) ∈ _
    rw [show ((c : 𝓞 X.E) : X.E) = (c : X.E) from map_natCast (algebraMap (𝓞 X.E) X.E) c]
    rcases expS_cases S hS Q with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ | ⟨e1, -⟩
    · rw [e1, zpow_one, inv_smul_smul₀ hc0]; exact hm
    · rw [e1, zpow_neg, inv_inv, zpow_one]; exact nat_smul_mem (nat_smul_mem hm c) c
    · rw [e1, zpow_zero, inv_one, one_smul]; exact nat_smul_mem hm c
  have hdvd := relIndex_dvd_of_le (halfBO S (per A N N') c).toAddSubgroup
    ((per A N N').toAddSubgroup ⊓ (halfAO S (per A N N') c).toAddSubgroup) (per A N N').toAddSubgroup inf_le_left
  set n := (halfBO S (per A N N') c).toAddSubgroup.relIndex
    ((per A N N').toAddSubgroup ⊓ (halfAO S (per A N N') c).toAddSubgroup) with hn
  have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hBM hdvd
  refine ⟨n, hn0, hdvd, fun x hx t ht htx R hR => ?_⟩

  obtain ⟨RA, hRA⟩ := (GlobalTheory.RepsMod.reps_facts _).1 _ _ hn0
  have hRA' := reps_map _ hinj hRA
  rw [AddSubgroup.map_inf _ _ _ hinj] at hRA'
  have hSA : IsReps (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c)
      (repsOf _ _) := repsOf_spec ⟨_, hRA'⟩
  have hcard : (repsOf (BC (X.embC A.σ₀) A.δ A.AA S N N' c)
      (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c)).card = n := by
    rw [(GlobalTheory.RepsMod.reps_facts _).2.1 _ _ _ hSA, hn, ← AddSubgroup.relIndex_map_map_of_injective _ _ hinj,
      AddSubgroup.map_inf _ _ _ hinj]
    rfl
  have hR' : IsReps (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c) _ := reps_map _ hinj hR
  have hSB : IsReps (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (repsOf _ _) :=
    repsOf_spec ⟨_, hR'⟩

  have hinv : ∀ y ∈ (halfBO S (per A N N') c).toAddSubgroup, ∀ l ∈ (per A N N').toAddSubgroup,
      l ∈ (halfBO S (per A N N') c).toAddSubgroup → Wx A (y + l) (A.e a b N N') = Wx A y (A.e a b N N') := by
    intro y hy l hl hl'
    rw [← Wx_mul A (hBB y hy l hl')]
    congr 1
    funext z
    exact hfix _ ⟨l, hl, rfl⟩ z
  have hshift : ∀ u ∈ halfBO S (per A N N') c, Wx A u (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) =
      fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z := by
    intro u hu
    rw [Wx_sum]
    funext z
    rw [sum_reps_eq (fun y => Wx A y (A.e a b N N') z) hR (reps_shift hR hu)
      (fun y hy l hl hl' => by rw [hinv y hy l hl hl']), Finset.sum_map]
    exact Finset.sum_congr rfl fun y hy => by rw [Wx_mul A (hBB u hu y (hR.1 y hy))]; rfl

  have hxi : xiS (HV A.sc) (alV A.d A.sc) (volC A.AA S N N')
      (repsOf (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c))
      (repsOf (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c))
      (indL (BC (X.embC A.σ₀) A.δ A.AA S N N' c)) (A.e a b N N') =
      fun z => ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ)⁻¹ * (((volC A.AA S N N' : ℝ) : ℂ) / (n : ℂ)) *
        ∑ y ∈ R, Wx A y (A.e a b N N') z := by
    funext z
    have e1 : ∑ y ∈ R, Wx A y (A.e a b N N') z =
        ∑ v ∈ repsOf (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c),
          alV A.d A.sc v * opU (HV A.sc) v (A.e a b N N') z := by
      rw [sum_reps_eq (fun v => alV A.d A.sc v * opU (HV A.sc) v (A.e a b N N') z) hSB hR' ?_, Finset.sum_map]
      · rfl
      · rintro _ ⟨y, hy, rfl⟩ _ ⟨l, hl, rfl⟩ ⟨l', hl', e⟩
        obtain rfl := hinj e
        rw [← map_add]
        exact congrFun (hinv y hy l' hl hl') z
    rw [e1, Finset.mul_sum, xiS, sumU]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨y, hy, rfl⟩ := hSB.1 v hv
    rw [hatS_ind _ _ hSA, hcard, mul_assoc]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨n₁, h₁⟩ := hBB u hu y hy
    obtain ⟨n₂, h₂⟩ := hBB y hy u hu
    exact ((GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b).2.2.2.2.2.1 y u).2
      ⟨n₁ - n₂, by rw [(GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b).2.2.1, h₁, h₂]; push_cast; ring⟩

  have hlift : A.IsLift S N N' c x (A.liftW S N N' c x) :=
    Classical.epsilon_spec (p := A.IsLift S N N' c x) ⟨t, ⟨cA * c, Nat.mul_pos hcA hc, ht⟩, htx⟩
  obtain ⟨⟨c', hc', hs⟩, hsx⟩ := hlift
  set s := A.liftW S N N' c x with hs_def
  obtain ⟨hB, hcoc⟩ := two_lifts A hX hδ hL hS hc hc' (Nat.mul_pos hcA hc) hs ht (by
    intro P hP
    obtain ⟨h, hh, e⟩ := sub_mem htx hsx
    have e' : t - s = (c : X.E) • h := by
      rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul (𝓞 X.E), ← sub_sub_sub_cancel_right t s x]
      exact e.symm
    rw [e', inv_smul_smul₀ hc0]
    exact (hloc P (hU P hP) h).2 (hh P hP))
  have hW : Wx A (-t) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) = Wx A (-s) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) := by
    conv_lhs => rw [← hshift _ hB, Wx_mul A hcoc]
    congr 1
    abel
  rw [hW]
  funext z
  have hv := volC_pos A hFG hAA S hN hN'
  have hsq : ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) * ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) = (volC A.AA S N N' : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv.le]
  have hsq0 : ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hv).ne'
  have hα : alV A.d A.sc (emb A (-s)) = alV A.d A.sc (embH (X.embC A.σ₀) A.δ s) := by
    simp [emb, alV, alphaQ, Formalism.L2.Th1.H.qOf]
  have hem : emb A (-s) = -embH (X.embC A.σ₀) A.δ s := map_neg _ _
  rw [Amb.thInd, xiInd, ← hs_def, hxi, Wx]
  simp only [hα]
  rw [hem, opU, opU, ← hsq]
  field_simp
end Main
end GlobalTheory.MomT.ThShape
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S : Finset (HeightOneSpectrum (𝓞 X.E))) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (cA c : ℕ), X.Ok → A.LaHyp a b S → A.AA ≠ ⊥ → IsSdLat N → IsSdLat N' → 0 < cA → 0 < c → ∃ n : ℕ, n ≠ 0 ∧ n ∣ (halfBO S (per A N N') c).toAddSubgroup.relIndex (per A N N').toAddSubgroup ∧ ∀ x ∈ divLat cA (homAt S N N'), ∀ t ∈ halfAO S (per A N N') (cA * c), t - x ∈ mulLat c (homAt S N N') → ∀ R : Finset (HomE X.E a b), IsReps (per A N N').toAddSubgroup (halfBO S (per A N N') c).toAddSubgroup R → A.thInd S N N' c x = fun z => (n : ℂ)⁻¹ * Wx A (-t) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) z := by
  first | exact @GlobalTheory.MomT.ThShape.thInd_shape | exact GlobalTheory.MomT.ThShape.thInd_shape | (intros; apply GlobalTheory.MomT.ThShape.thInd_shape <;> assumption)
