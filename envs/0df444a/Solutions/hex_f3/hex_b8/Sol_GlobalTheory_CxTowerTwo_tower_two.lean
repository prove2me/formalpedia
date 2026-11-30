-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.tower_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:25:33.074246+00:00
-- url     : https://prove2.me/submissions/8d68d3cc-d3aa-4975-88f2-fd0cb035db7c

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
import Theorems.hex_76.hex_a8.Thm_GlobalTheory_CxTowerTwo_cx_D1_D0_eq_zero
import Theorems.hex_c3.hex_59.Thm_GlobalTheory_CxTowerTwo_first_diagonal_phase_mem_unitary
import Theorems.hex_11.hex_67.Thm_GlobalTheory_CxTowerTwo_inj1
import Theorems.hex_f8.hex_7f.Thm_GlobalTheory_CxTowerTwo_inj2
import Theorems.hex_d0.hex_4a.Thm_GlobalTheory_CxTowerTwo_surj1
import Theorems.hex_c2.hex_92.Thm_GlobalTheory_CxTowerTwo_surj2
import Theorems.hex_76.hex_2d.Thm_GlobalTheory_CxTowerTwo_h2_bijective_of_surj_of_inj_on_cocycles
import Theorems.hex_de.hex_0d.Thm_GlobalTheory_CxTowerTwo_level_p0_surjective
import Theorems.hex_a3.hex_ee.Thm_GlobalTheory_CxTowerTwo_level_p1_surjective
import Theorems.hex_d1.hex_a8.Thm_GlobalTheory_CxTowerTwo_ex4
import Theorems.hex_fa.hex_13.Thm_GlobalTheory_CxTowerTwo_glueZeroCochain_apply_of_tower
import Theorems.hex_13.hex_05.Thm_GlobalTheory_CxTowerTwo_glueOneCochain_apply_of_tower
import Theorems.hex_4b.hex_a3.Thm_GlobalTheory_CxTowerTwo_glueTwoCochain_apply_of_tower
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_63.hex_33.Thm_GlobalTheory_T_tower_complex_lift_and_extension_lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
open ObjectProperty
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution : ∀ (C : Type 1) [Category.{0} C] (D : Type) [Category.{0} D] (K : Cx C)
    (P : ℕ → ObjectProperty C) (ℓ : D ⥤ C) (N₀ : ℕ), (∀ m n T, m ≤ n → P m T → P n T) →
    (∀ T, ∃ n, P n T) → (∀ N, N₀ ≤ N → ∃ h : ∀ U, P N (ℓ.obj U),
      ((K.res (P N).ι).resMap ((P N).lift ℓ h)).Bij) → Function.Bijective (K.resMap ℓ).h2 := by
  intro C _ D _ K P ℓ N₀ hP hPex hB
  let Q : ℕ → ObjectProperty C := fun n ↦ P (N₀ + n)
  have hQ : ∀ m n T, m ≤ n → Q m T → Q n T := fun m n T h ↦ hP _ _ T (by omega)
  have hQex : ∀ T, ∃ n, Q n T := fun T ↦
    let ⟨n, hn⟩ := hPex T; ⟨n, hP _ _ _ (by omega) hn⟩
  have hB' : ∀ n, ∃ h : ∀ U, Q n (ℓ.obj U), ((K.res (Q n).ι).resMap ((Q n).lift ℓ h)).Bij :=
    fun n ↦ hB _ (by omega)
  choose hl hbij using hB'
  let μ : ∀ n, CxMap (K.res (Q n).ι) (K.res ℓ) := fun n ↦ (K.res (Q n).ι).resMap ((Q n).lift ℓ (hl n))
  have hμ : ∀ n, (Function.Injective (μ n).h1 ∧ Function.Surjective (μ n).h1) ∧
      (Function.Injective (μ n).h2 ∧ Function.Surjective (μ n).h2) := fun n ↦ (hbij n).2
  let ρ : ∀ n, CxMap (K.res (Q (n + 1)).ι) (K.res (Q n).ι) := fun n ↦
    lvl K (P := Q n) (P' := Q (n + 1)) (fun T hT ↦ hQ n (n + 1) T (Nat.le_succ n) hT)
  have hμρ1 : ∀ n x, (μ n).p1 ((ρ n).p1 x) = (μ (n + 1)).p1 x := fun n x ↦ rfl
  have hμρ2 : ∀ n x, (μ n).p2 ((ρ n).p2 x) = (μ (n + 1)).p2 x := fun n x ↦ rfl
  have hS2 : ∀ n, ∀ b ∈ (K.res (Q n).ι).Z2, ∃ b' ∈ (K.res (Q (n + 1)).ι).Z2, ∃ a,
      b = (ρ n).p2 b' + (K.res (Q n).ι).D1 a := by
    intro n b hb
    obtain ⟨b', hb', w, hw⟩ := surj2 (μ (n + 1)) (hμ (n + 1)).2.2 ((μ n).p2 b) ((μ n).p2_mem_Z2_of_mem_Z2 hb)
    have hz : (μ n).p2 (b - (ρ n).p2 b') = (K.res ℓ).D1 w := by
      rw [map_sub, hμρ2, hw]; abel
    obtain ⟨v, hv⟩ := inj2 (μ n) (hμ n).2.1 _ (sub_mem hb ((ρ n).p2_mem_Z2_of_mem_Z2 hb')) w hz
    exact ⟨b', hb', v, by rw [hv]; abel⟩
  have hS1 : ∀ n (a : (K.res (Q n).ι).T1), (K.res (Q n).ι).D1 a = 0 → ∃ a' w,
      (K.res (Q (n + 1)).ι).D1 a' = 0 ∧ a = (ρ n).p1 a' + (K.res (Q n).ι).D0 w := by
    intro n a ha
    obtain ⟨a', ha', w, hw⟩ := surj1 (μ (n + 1)) (hμ (n + 1)).1.2 ((μ n).p1 a) ((μ n).z1 ⟨a, ha⟩).2
    have hz : (μ n).p1 (a - (ρ n).p1 a') = (K.res ℓ).D0 w := by
      rw [map_sub, hμρ1, hw]; abel
    have hmem : a - (ρ n).p1 a' ∈ (K.res (Q n).ι).Z1 := sub_mem ha ((ρ n).z1 ⟨a', ha'⟩).2
    obtain ⟨v, hv⟩ := inj1 (μ n) (hμ n).1.1 _ hmem w hz
    exact ⟨a', v, ha', by rw [hv]; abel⟩
  apply h2_bijective_of_surj_of_inj_on_cocycles (K.resMap ℓ)
  · intro y hy
    obtain ⟨x, hx, w, hw⟩ := surj2 (μ 0) (hμ 0).2.2 y hy
    obtain ⟨b, hb0, hbZ, hbc⟩ := GlobalTheory.T.tower_complex_lift_and_extension_lemmas.2 (fun n ↦ (K.res (Q n).ι).T1)
      (fun n ↦ (K.res (Q n).ι).T2) (fun n ↦ (K.res (Q n).ι).Z2) (fun n ↦ (K.res (Q n).ι).D1)
      (fun n ↦ (ρ n).p1) (fun n ↦ (ρ n).p2) (fun n x ↦ first_diagonal_phase_mem_unitary _ x) (fun n x ↦ (ρ n).pullback_secondDifferential x)
      (fun n ↦ level_p1_surjective K _) (fun n x hx ↦ (ρ n).p2_mem_Z2_of_mem_Z2 hx) hS2 x hx
    have hc2 := fun (n : ℕ) (T T' T'' : C) (φ : T ⟶ T') (ψ : T' ⟶ T'') (h : Q n T) (h' : Q n T') (h'' : Q n T'') (_ : Q (n + 1) T) (_ : Q (n + 1) T') (_ : Q (n + 1) T'') ↦
      congrArg (fun q : (K.res (Q n).ι).T2 ↦ q.1 ⟨T, h⟩ ⟨T', h'⟩ ⟨T'', h''⟩ (homMk φ) (homMk ψ)) (hbc n)
    have hc1 := fun (n : ℕ) (T T' : C) (φ : T ⟶ T') (h : Q n T) (h' : Q n T') (_ : Q (n + 1) T) (_ : Q (n + 1) T') ↦
      congrArg (fun q : (K.res (Q n).ι).T2 ↦ q.2.1 ⟨T, h⟩ ⟨T', h'⟩ (homMk φ)) (hbc n)
    have hc0 := fun (n : ℕ) (T : C) (h : Q n T) (_ : Q (n + 1) T) ↦
      congrArg (fun q : (K.res (Q n).ι).T2 ↦ q.2.2 ⟨T, h⟩) (hbc n)
    have e2 := glueTwoCochain_apply_of_tower hQ hQex K.M0 (fun n ↦ (b n).1) hc2
    have e1 := glueOneCochain_apply_of_tower hQ hQex K.M1 (fun n ↦ (b n).2.1) hc1
    have e0 := glueZeroCochain_apply_of_tower hQ hQex K.M2 (fun n ↦ (b n).2.2) hc0
    refine ⟨(glue2 hQ hQex K.M0 (fun n ↦ (b n).1), glue1 hQ hQex K.M1 (fun n ↦ (b n).2.1),
      glue0 hQex K.M2 (fun n ↦ (b n).2.2)), ?_, w, ?_⟩
    · refine ⟨fun T T' T'' T''' φ ψ χ ↦ ?_, fun T T' T'' φ ψ ↦ ?_, fun T T' φ ↦ ?_, fun T ↦ ?_⟩
      · obtain ⟨m, h1, h2, h3, h4⟩ := ex4 hQ hQex T T' T'' T'''
        dsimp only
        rw [e2 m T T' T'' φ ψ h1 h2 h3, e2 m T T'' T''' (φ ≫ ψ) χ h1 h3 h4, e2 m T T' T''' φ (ψ ≫ χ) h1 h2 h4,
          e2 m T' T'' T''' ψ χ h2 h3 h4]
        exact (hbZ m).1 ⟨T, h1⟩ ⟨T', h2⟩ ⟨T'', h3⟩ ⟨T''', h4⟩ (homMk φ) (homMk ψ) (homMk χ)
      · obtain ⟨m, h1, h2, h3⟩ := ex3 hQ hQex T T' T''
        dsimp only
        rw [e1 m T T'' (φ ≫ ψ) h1 h3, e1 m T T' φ h1 h2, e1 m T' T'' ψ h2 h3, e2 m T T' T'' φ ψ h1 h2 h3]
        exact (hbZ m).2.1 ⟨T, h1⟩ ⟨T', h2⟩ ⟨T'', h3⟩ (homMk φ) (homMk ψ)
      · obtain ⟨m, h1, h2⟩ := ex2 hQ hQex T T'
        dsimp only
        rw [e0 m T' h2, e0 m T h1, e1 m T T' φ h1 h2]
        exact (hbZ m).2.2.1 ⟨T, h1⟩ ⟨T', h2⟩ (homMk φ)
      · obtain ⟨m, h1⟩ := hQex T
        dsimp only
        rw [e0 m T h1]
        exact (hbZ m).2.2.2 ⟨T, h1⟩
    · have hp : (K.resMap ℓ).p2 (glue2 hQ hQex K.M0 (fun n ↦ (b n).1), glue1 hQ hQex K.M1 (fun n ↦ (b n).2.1),
          glue0 hQex K.M2 (fun n ↦ (b n).2.2)) = (μ 0).p2 (b 0) := by
        refine Prod.ext (funext fun U ↦ funext fun U' ↦ funext fun U'' ↦ funext fun φ ↦ funext fun ψ ↦ ?_)
          (Prod.ext (funext fun U ↦ funext fun U' ↦ funext fun φ ↦ ?_) (funext fun U ↦ ?_))
        · exact e2 0 _ _ _ (ℓ.map φ) (ℓ.map ψ) (hl 0 U) (hl 0 U') (hl 0 U'')
        · exact e1 0 _ _ (ℓ.map φ) (hl 0 U) (hl 0 U')
        · exact e0 0 _ (hl 0 U)
      rw [hp, hb0]; exact hw
  · intro x hx w hw
    let bx : ∀ n, (K.res (Q n).ι).T2 := fun n ↦ (K.resMap (Q n).ι).p2 x
    have hbx : ∀ n, ∃ a, (K.res (Q n).ι).D1 a = bx n := fun n ↦
      inj2 (μ n) (hμ n).2.1 (bx n) ((K.resMap (Q n).ι).p2_mem_Z2_of_mem_Z2 hx) w hw
    obtain ⟨a, hac, had⟩ := GlobalTheory.T.tower_complex_lift_and_extension_lemmas.1 (fun n ↦ (K.res (Q n).ι).M0.c0) (fun n ↦ (K.res (Q n).ι).T1)
      (fun n ↦ (K.res (Q n).ι).T2) (fun n ↦ (K.res (Q n).ι).D0) (fun n ↦ (K.res (Q n).ι).D1)
      (fun n ↦ (ρ n).p0) (fun n ↦ (ρ n).p1) (fun n ↦ (ρ n).p2) (fun n x ↦ cx_D1_D0_eq_zero _ x)
      (fun n x ↦ (ρ n).pullback_firstDifferential x) (fun n x ↦ (ρ n).pullback_secondDifferential x) (fun n ↦ level_p0_surjective K _) hS1 bx
      (fun n ↦ rfl) (fun n ↦ hbx n)
    have hc1 := fun (n : ℕ) (T T' : C) (φ : T ⟶ T') (h : Q n T) (h' : Q n T') (_ : Q (n + 1) T) (_ : Q (n + 1) T') ↦
      congrArg (fun q : (K.res (Q n).ι).T1 ↦ q.1 ⟨T, h⟩ ⟨T', h'⟩ (homMk φ)) (hac n)
    have hc0 := fun (n : ℕ) (T : C) (h : Q n T) (_ : Q (n + 1) T) ↦
      congrArg (fun q : (K.res (Q n).ι).T1 ↦ q.2 ⟨T, h⟩) (hac n)
    have e1 := glueOneCochain_apply_of_tower hQ hQex K.M0 (fun n ↦ (a n).1) hc1
    have e0 := glueZeroCochain_apply_of_tower hQ hQex K.M1 (fun n ↦ (a n).2) hc0
    refine ⟨(glue1 hQ hQex K.M0 (fun n ↦ (a n).1), glue0 hQex K.M1 (fun n ↦ (a n).2)), ?_⟩
    refine Prod.ext (funext fun T ↦ funext fun T' ↦ funext fun T'' ↦ funext fun φ ↦ funext fun ψ ↦ ?_)
      (Prod.ext (funext fun T ↦ funext fun T' ↦ funext fun φ ↦ ?_) (funext fun T ↦ ?_))
    · obtain ⟨m, h1, h2, h3⟩ := ex3 hQ hQex T T' T''
      simp only [Cx.D1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [e1 m T T' φ h1 h2, e1 m T T'' (φ ≫ ψ) h1 h3, e1 m T' T'' ψ h2 h3]
      exact congrArg (fun q : (K.res (Q m).ι).T2 ↦ q.1 ⟨T, h1⟩ ⟨T', h2⟩ ⟨T'', h3⟩ (homMk φ) (homMk ψ)) (had m)
    · obtain ⟨m, h1, h2⟩ := ex2 hQ hQex T T'
      simp only [Cx.D1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [e0 m T' h2, e0 m T h1, e1 m T T' φ h1 h2]
      exact congrArg (fun q : (K.res (Q m).ι).T2 ↦ q.2.1 ⟨T, h1⟩ ⟨T', h2⟩ (homMk φ)) (had m)
    · obtain ⟨m, h1⟩ := hQex T
      simp only [Cx.D1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [e0 m T h1]
      exact congrArg (fun q : (K.res (Q m).ι).T2 ↦ q.2.2 ⟨T, h1⟩) (had m)
end GlobalTheory.CxTowerTwo
