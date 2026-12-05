-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.firstChern_family_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:23:12.217673+00:00
-- url     : https://prove2.me/submissions/8ef80027-9c46-482f-aaec-30df5be83f92

import Mathlib
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Definitions.hex_7b.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleChernClassEqKummerClass
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Definitions.hex_d4.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernRestrictionCocycle
import Theorems.hex_7b.hex_28.Thm_CrystallineSemistableComparison_B_dd_red
import Theorems.hex_b4.hex_9c.Thm_CrystallineSemistableComparison_HT_constant_weight_sum_bound_bij_three
import Theorems.hex_5a.hex_89.Thm_CrystallineSemistableComparison_HT_constant_weight_sum_bound_isFirstChernJ_base_change
import Theorems.hex_6d.hex_0c.Thm_CrystallineSemistableComparison_HT_constant_weight_sum_bound_sub_bij
import Theorems.hex_47.hex_20.Thm_CrystallineSemistableComparison_HT_constant_weight_sum_bound_sub_d
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_00.hex_92.Thm_CrystallineSemistableComparison_Pb_clift_ex
import Theorems.hex_8f.hex_c0.Thm_CrystallineSemistableComparison_Pb_zar
import Theorems.hex_c9.hex_61.Thm_CrystallineSemistableComparison_Pb_zar2
import Theorems.hex_d8.hex_06.Thm_GlobalTheory_CompanionTheory_CocCls_alt3
import Theorems.hex_89.hex_11.Thm_GlobalTheory_CompanionTheory_CocCls_alt4
import Theorems.hex_de.hex_f5.Thm_GlobalTheory_CompanionTheory_CocCls_dlog_arrow
import Theorems.hex_16.hex_20.Thm_GlobalTheory_CompanionTheory_CocCls_exists_v
import Theorems.hex_a3.hex_ab.Thm_GlobalTheory_CompanionTheory_CocCls_map_id_of
import Theorems.hex_7a.hex_49.Thm_GlobalTheory_CompanionTheory_CocCls_red_Ef
import Theorems.hex_50.hex_f2.Thm_GlobalTheory_CompanionTheory_CocCls_red_Rf
import Theorems.hex_0c.hex_c7.Thm_GlobalTheory_CompanionTheory_CocCls_red_um
import Theorems.hex_e1.hex_3a.Thm_GlobalTheory_CompanionTheory_CocCls_rel_closed
import Theorems.hex_14.hex_00.Thm_GlobalTheory_CompanionTheory_CocCls_rel_ind
import Theorems.hex_0f.hex_56.Thm_GlobalTheory_CompanionTheory_CocCls_sub_one_mem
import Theorems.hex_ff.hex_e7.Thm_GlobalTheory_CompanionTheory_CrystallineChernClass_inU_top
import Theorems.hex_14.hex_9c.Thm_GlobalTheory_CompanionTheory_CrystallineChernClass_lifts_map
import Theorems.hex_b5.hex_6c.Thm_GlobalTheory_CompanionTheory_CrystallineChernClass_st_le_lifts
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_CompanionTheory_FirstChernClassFactorial_factorial_acr
import Theorems.hex_49.hex_41.Thm_GlobalTheory_CompanionTheory_TruncLog_factorial_mul_dpow_eq_zero
import Theorems.hex_ed.hex_50.Thm_GlobalTheory_CompanionTheory_TruncLog_one_add_pow_mul_sum
import Theorems.hex_a7.hex_90.Thm_GlobalTheory_CompanionTheory_TruncLog_sum_antidiagonal_eq_sum_box
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace PAlg
variable (A B C : PAlg l)
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace PAlg
variable (A B C : PAlg l)
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
section Abstract
variable {B : Type*} [CommRing B]
end Abstract
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
section ExtGeneric
variable {A B : Type*} [CommRing A] [CommRing B]
end ExtGeneric
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
section ExtGeneric
variable {A B : Type*} [CommRing A] [CommRing B]
end ExtGeneric
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
section Ext
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
end Ext
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.B
open PAlg
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O]
variable (F : Fn O) (κ : O →+* OC l)
end CrystallineSemistableComparison.B
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.B
open PAlg
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O]
variable (F : Fn O) (κ : O →+* OC l)
end CrystallineSemistableComparison.B
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.B
open PAlg
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O]
variable (F : Fn O) (κ : O →+* OC l)
end CrystallineSemistableComparison.B
end
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
namespace GlobalTheory.CompanionTheory.TruncLog
variable {A : Type} [CommRing A] {J : Ideal A} (δ : DividedPowers J)
theorem dlog_mul {A : Type} [CommRing A] {J : Ideal A} (δ : DividedPowers J) (N : ℕ)
    (h : ∀ k, N ≤ k → ∀ x ∈ J, (k.factorial : A) * δ.dpow (k + 1) x = 0) (v w : A)
    (hv : v - 1 ∈ J) (hw : w - 1 ∈ J) :
    B.dlog δ N (v * w) = B.dlog δ N v + B.dlog δ N w := by
  obtain ⟨x, rfl⟩ : ∃ x, v = 1 + x := ⟨v - 1, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, w = 1 + y := ⟨w - 1, by ring⟩
  have hx : x ∈ J := by simpa using hv
  have hy : y ∈ J := by simpa using hw
  have hvy : (1 + x) * y ∈ J := J.mul_mem_left _ hy
  have hz : x + (1 + x) * y ∈ J := J.add_mem hx hvy
  have dl : ∀ t : A, B.dlog δ N (1 + t) =
      ∑ k ∈ Finset.range N, (-1 : A) ^ k * (k.factorial : A) * δ.dpow (k + 1) t := by
    intro t; simp [B.dlog]
  have dz : B.dlog δ N ((1 + x) * (1 + y)) =
      ∑ k ∈ Finset.range N, (-1 : A) ^ k * (k.factorial : A) * δ.dpow (k + 1) (x + (1 + x) * y) := by
    have : (1 + x) * (1 + y) = 1 + (x + (1 + x) * y) := by ring
    rw [this, dl]
  let g : ℕ → ℕ → A := fun a b => (-1 : A) ^ (a + b + 1) * ((a + b - 1).factorial : A) *
    δ.dpow a x * ((1 + x) ^ b * δ.dpow b y)
  have hg : ∀ a b, N < a ∨ N < b → g a b = 0 := by
    intro a b hab
    rcases hab with hab | hab
    · have := factorial_mul_dpow_eq_zero δ (fun k hk => h k hk x hx) (a := a) (k := a + b - 1)
        hab (by omega)
      simp only [g]
      rw [mul_assoc ((-1 : A) ^ (a + b + 1)), this]
      ring
    · have := factorial_mul_dpow_eq_zero δ (fun k hk => h k hk y hy) (a := b) (k := a + b - 1)
        hab (by omega)
      simp only [g]
      linear_combination
        ((-1 : A) ^ (a + b + 1) * δ.dpow a x * (1 + x) ^ b) * this
  have s1 : B.dlog δ N ((1 + x) * (1 + y)) = ∑ k ∈ Finset.range (2 * N),
      (-1 : A) ^ k * (k.factorial : A) * δ.dpow (k + 1) (x + (1 + x) * y) := by
    rw [dz]
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [mul_assoc, h k hk _ hz, mul_zero]
  have s2 : ∀ k, (-1 : A) ^ k * (k.factorial : A) * δ.dpow (k + 1) (x + (1 + x) * y) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1), g p.1 p.2 := by
    intro k
    rw [δ.dpow_add hx hvy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = k + 1 := by simpa using hp
    simp only [g]
    rw [hp', δ.dpow_mul hy, show k + 1 - 1 = k by omega]
    ring
  have s3 := sum_antidiagonal_eq_sum_box g (N := N) (M := 2 * N) le_rfl hg
  rw [Finset.sum_range_succ'] at s3
  have s4 : ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), g a b =
      g 0 0 + (B.dlog δ N (1 + x) + B.dlog δ N (1 + y)) := by
    rw [Finset.sum_comm, Finset.sum_range_succ', Finset.sum_range_succ' (fun a => g a 0), dl, dl]
    have t1 : ∀ k, g (k + 1) 0 = (-1 : A) ^ k * (k.factorial : A) * δ.dpow (k + 1) x := by
      intro k
      simp only [g, add_zero, pow_zero, δ.dpow_zero hy, show k + 1 - 1 = k by omega]
      ring
    have t2 : ∀ b, ∑ a ∈ Finset.range (N + 1), g a (b + 1) =
        (-1 : A) ^ b * (b.factorial : A) * δ.dpow (b + 1) y := by
      intro b
      rw [← one_add_pow_mul_sum δ hx (fun k hk => h k hk x hx) b]
      simp only [g]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show a + (b + 1) - 1 = a + b by omega]
      ring
    simp only [t1, t2]
    ring
  have s5 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0, g p.1 p.2 = g 0 0 := by simp
  rw [s5, s4] at s3
  simp only [← s2] at s3
  rw [s1]
  linear_combination s3
end GlobalTheory.CompanionTheory.TruncLog
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.divided_power_log_multiplicative : ∀ {A : Type} [CommRing A] {J : Ideal A} (δ : DividedPowers J) (N : ℕ),
    (∀ k, N ≤ k → ∀ x ∈ J, (k.factorial : A) * δ.dpow (k + 1) x = 0) → ∀ v w : A, v - 1 ∈ J → w - 1 ∈ J →
    B.dlog δ N (v * w) = B.dlog δ N v + B.dlog δ N w := by
  first | exact @GlobalTheory.CompanionTheory.TruncLog.dlog_mul | exact GlobalTheory.CompanionTheory.TruncLog.dlog_mul | (intros; apply GlobalTheory.CompanionTheory.TruncLog.dlog_mul <;> assumption)
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
namespace GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
section Ring
variable {A A' : Type} [CommRing A] [CommRing A'] {J : Ideal A} {J' : Ideal A'}
theorem dlog_rel (δ : DividedPowers J) (N : ℕ)
    (hN : ∀ k, N ≤ k → ∀ x ∈ J, (k.factorial : A) * δ.dpow (k + 1) x = 0) {a b c e : A}
    (ha : a - 1 ∈ J) (hb : b - 1 ∈ J) (hc : c - 1 ∈ J) (he : e - 1 ∈ J) (h : a * b = c * e) :
    dlog δ N a + dlog δ N b = dlog δ N c + dlog δ N e := by
  rw [← GlobalTheory.T.divided_power_log_multiplicative δ N hN a b ha hb, ← GlobalTheory.T.divided_power_log_multiplicative δ N hN c e hc he, h]
end Ring
end GlobalTheory.CompanionTheory.CocCls
end
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
namespace GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
section Cocycle
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {C : Type 1} [Category.{0} C] {G : C ⥤ Thick ((schFn q).cr b ht κ)} {D : E.LineData X}
theorem closed (Λ : CLift G D) {R : Type} [CommRing R] (c : R →+* b.R) (N : ℕ)
    (hN : ∀ T k, N ≤ k → ∀ x ∈ (G.obj T).J, (k.factorial : (G.obj T).B) * (G.obj T).δ.dpow (k + 1) x = 0) :
    CH.d _ 2 (Λ.coc c N) = 0 := by
  funext s
  change ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast i s)).hom (Λ.coc c N (GlobalTheory.CatH.face i s)) = 0
  rw [Fin.sum_univ_four]
  have h0 : GlobalTheory.CatH.toLast (0 : Fin 4) s = 𝟙 _ := s.map_id _
  have h1 : GlobalTheory.CatH.toLast (1 : Fin 4) s = 𝟙 _ := s.map_id _
  have h2 : GlobalTheory.CatH.toLast (2 : Fin 4) s = 𝟙 _ := s.map_id _
  let f := s.map' 0 1
  let g := s.map' 1 2
  let h := s.map' 2 3
  have hgh : s.map' 1 3 = g ≫ h := s.map'_comp 1 2 3
  have hfg : s.map' 0 2 = f ≫ g := s.map'_comp 0 1 2
  have hfgh : s.map' 0 3 = f ≫ g ≫ h := (s.map'_comp 0 1 3).trans (congrArg _ hgh)
  have r0 : Λ.r (GlobalTheory.CatH.face 0 s) = Rf Λ g h (g ≫ h) := by rw [← hgh]; rfl
  have r1 : Λ.r (GlobalTheory.CatH.face 1 s) = Rf Λ (f ≫ g) h (f ≫ g ≫ h) := by rw [← hfgh, ← hfg]; rfl
  have r2 : Λ.r (GlobalTheory.CatH.face 2 s) = Rf Λ f (g ≫ h) (f ≫ g ≫ h) := by rw [← hfgh, ← hgh]; rfl
  have r3 : Λ.r (GlobalTheory.CatH.face 3 s) = Rf Λ f g (f ≫ g) := by rw [← hfg]; rfl
  have m0 := red_Rf Λ g h
  have m1 : red _ G (Rf Λ (f ≫ g) h (f ≫ g ≫ h)) = 1 := by
    have := red_Rf Λ (f ≫ g) h
    rwa [Category.assoc] at this
  have m2 := red_Rf Λ f (g ≫ h)
  have m3 : red _ G (um h G (Rf Λ f g (f ≫ g))) = 1 := by rw [red_um, red_Rf, map_one]
  have key := dlog_rel (G.obj (s.obj (Fin.last 3))).δ N (hN _) (sub_one_mem m0) (sub_one_mem m2) (sub_one_mem m1)
    (sub_one_mem m3) (congrArg Units.val (rel_closed Λ f g h))
  have v0 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 0 s)).hom (Λ.coc c N (GlobalTheory.CatH.face 0 s)) =
      dlog (G.obj (s.obj (Fin.last 3))).δ N (Rf Λ g h (g ≫ h)).val :=
    (map_id_of _ _ h0 _).trans (congrArg (fun u : ((G.obj (s.obj (Fin.last 3))).B)ˣ => dlog (G.obj (s.obj (Fin.last 3))).δ N u.val) r0)
  have v1 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 1 s)).hom (Λ.coc c N (GlobalTheory.CatH.face 1 s)) =
      dlog (G.obj (s.obj (Fin.last 3))).δ N (Rf Λ (f ≫ g) h (f ≫ g ≫ h)).val :=
    (map_id_of _ _ h1 _).trans (congrArg (fun u : ((G.obj (s.obj (Fin.last 3))).B)ˣ => dlog (G.obj (s.obj (Fin.last 3))).δ N u.val) r1)
  have v2 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 2 s)).hom (Λ.coc c N (GlobalTheory.CatH.face 2 s)) =
      dlog (G.obj (s.obj (Fin.last 3))).δ N (Rf Λ f (g ≫ h) (f ≫ g ≫ h)).val :=
    (map_id_of _ _ h2 _).trans (congrArg (fun u : ((G.obj (s.obj (Fin.last 3))).B)ˣ => dlog (G.obj (s.obj (Fin.last 3))).δ N u.val) r2)
  have v3 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 3 s)).hom (Λ.coc c N (GlobalTheory.CatH.face 3 s)) =
      dlog (G.obj (s.obj (Fin.last 3))).δ N (um h G (Rf Λ f g (f ≫ g))).val :=
    Eq.trans (congrArg (fun u : ((G.obj (s.obj ⟨2, by omega⟩)).B)ˣ => (G.map h).φ (dlog (G.obj (s.obj ⟨2, by omega⟩)).δ N u.val)) r3)
      (dlog_arrow h N (red_Rf Λ f g))
  refine alt4 ?_
  exact (congrArg₂ (· + ·) v0 v2).trans (key.trans (congrArg₂ (· + ·) v1 v3).symm)
end Cocycle
end GlobalTheory.CompanionTheory.CocCls
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.HT.constant_weight_sum_bound
open CH Pb GlobalTheory.CompanionTheory
section Core
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {D : E.LineData X} {Λ : Type} [CommRing Λ] (c : Λ →+* b.R) (N : ℕ)
section
variable {C : Type 1} [Category.{0} C] {G : C ⥤ Thick ((B.schFn q).cr b ht κ)}
variable (hN : ∀ T k, N ≤ k → ∀ x ∈ (G.obj T).J, (k.factorial : (G.obj T).B) * (G.obj T).δ.dpow (k + 1) x = 0)
include hN
theorem cocJ_closed (Lf : B.CLift G D) : d _ 2 (cocJ c N Lf) = 0 :=
  sub_d _ G 2 _ _ ((CocCls.closed Lf c N hN).trans (map_zero _).symm)
end
end Core
end CrystallineSemistableComparison.HT.constant_weight_sum_bound
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.HT.constant_weight_sum_bound
open CH Pb GlobalTheory.CompanionTheory
end CrystallineSemistableComparison.HT.constant_weight_sum_bound
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris GroundTheory.PAdicHodge Formalism.Per6
universe w w' v u v' u'
namespace CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
end CrystallineSemistableComparison.HT
end
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
namespace GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
section Ring
variable {A A' : Type} [CommRing A] [CommRing A'] {J : Ideal A} {J' : Ideal A'}
theorem divided_power_log_three_term_relation (δ : DividedPowers J) (N : ℕ)
    (hN : ∀ k, N ≤ k → ∀ x ∈ J, (k.factorial : A) * δ.dpow (k + 1) x = 0) {a b c e f : A}
    (ha : a - 1 ∈ J) (hb : b - 1 ∈ J) (hc : c - 1 ∈ J) (he : e - 1 ∈ J) (hf : f - 1 ∈ J)
    (h : a * b * c = e * f) :
    dlog δ N a + dlog δ N b + dlog δ N c = dlog δ N e + dlog δ N f := by
  have hab : a * b - 1 ∈ J := by
    have : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_right _ ha) hb
  rw [← GlobalTheory.T.divided_power_log_multiplicative δ N hN a b ha hb, ← GlobalTheory.T.divided_power_log_multiplicative δ N hN _ c hab hc, ← GlobalTheory.T.divided_power_log_multiplicative δ N hN e f he hf, h]
end Ring
end GlobalTheory.CompanionTheory.CocCls
end
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
namespace GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
section Cocycle
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {C : Type 1} [Category.{0} C] {G : C ⥤ Thick ((schFn q).cr b ht κ)} {D : E.LineData X}
section Ind
variable (Λ Λ' : CLift G D) (v : ∀ T : C, ((G.obj T).B)ˣ)
variable {Λ Λ' v}
variable (Λ Λ' v)
variable {Λ Λ' v}
theorem d_yc (hv : ∀ T, red T G (v T) = uq D (Λ.p T) (Λ'.p T) ((Λ.hp T).trans (Λ'.hp T).symm))
    {R : Type} [CommRing R] (c : R →+* b.R) (N : ℕ)
    (hN : ∀ T k, N ≤ k → ∀ x ∈ (G.obj T).J, (k.factorial : (G.obj T).B) * (G.obj T).δ.dpow (k + 1) x = 0) :
    CH.d _ 1 (yc Λ Λ' v c N) = Λ.coc c N - Λ'.coc c N := by
  funext s
  change ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast i s)).hom (yc Λ Λ' v c N (GlobalTheory.CatH.face i s)) =
    Λ.coc c N s - Λ'.coc c N s
  rw [Fin.sum_univ_three]
  have h0 : GlobalTheory.CatH.toLast (0 : Fin 3) s = 𝟙 _ := s.map_id _
  have h1 : GlobalTheory.CatH.toLast (1 : Fin 3) s = 𝟙 _ := s.map_id _
  let f := s.map' 0 1
  let g := s.map' 1 2
  have hfg : s.map' 0 2 = f ≫ g := s.map'_comp 0 1 2
  have r1 : Ef Λ Λ' v ((GlobalTheory.CatH.face 1 s).map' 0 1) = Ef Λ Λ' v (f ≫ g) := by rw [← hfg]; rfl
  have mr := red_Rf Λ f g
  have mr' := red_Rf Λ' f g
  have me0 := red_Ef hv g
  have me1 := red_Ef hv (f ≫ g)
  have me2 : red _ G (um g G (Ef Λ Λ' v f)) = 1 := by rw [red_um, red_Ef hv, map_one]
  have key := divided_power_log_three_term_relation (G.obj (s.obj (Fin.last 2))).δ N (hN _) (sub_one_mem me0) (sub_one_mem me2) (sub_one_mem mr')
    (sub_one_mem me1) (sub_one_mem mr) (congrArg Units.val (rel_ind f g))
  have v0 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 0 s)).hom (yc Λ Λ' v c N (GlobalTheory.CatH.face 0 s)) =
      dlog (G.obj (s.obj (Fin.last 2))).δ N (Ef Λ Λ' v g).val := map_id_of _ _ h0 _
  have v1 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 1 s)).hom (yc Λ Λ' v c N (GlobalTheory.CatH.face 1 s)) =
      dlog (G.obj (s.obj (Fin.last 2))).δ N (Ef Λ Λ' v (f ≫ g)).val :=
    (map_id_of _ _ h1 _).trans (congrArg (fun u : ((G.obj (s.obj (Fin.last 2))).B)ˣ => dlog (G.obj (s.obj (Fin.last 2))).δ N u.val) r1)
  have v2 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 2 s)).hom (yc Λ Λ' v c N (GlobalTheory.CatH.face 2 s)) =
      dlog (G.obj (s.obj (Fin.last 2))).δ N (um g G (Ef Λ Λ' v f)).val :=
    dlog_arrow g N (red_Ef hv f)
  have c1 : Λ.coc c N s = dlog (G.obj (s.obj (Fin.last 2))).δ N (Rf Λ f g (f ≫ g)).val := by
    change dlog _ N (Rf Λ f g (s.map' 0 2)).val = _
    rw [hfg]
  have c2 : Λ'.coc c N s = dlog (G.obj (s.obj (Fin.last 2))).δ N (Rf Λ' f g (f ≫ g)).val := by
    change dlog _ N (Rf Λ' f g (s.map' 0 2)).val = _
    rw [hfg]
  refine alt3 ?_
  rw [c2, v0, v2, v1, c1]
  exact key
end Ind
end Cocycle
end GlobalTheory.CompanionTheory.CocCls
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.HT.constant_weight_sum_bound
open CH Pb GlobalTheory.CompanionTheory
section Core
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {D : E.LineData X} {Λ : Type} [CommRing Λ] (c : Λ →+* b.R) (N : ℕ)
section
variable {C : Type 1} [Category.{0} C] {G : C ⥤ Thick ((B.schFn q).cr b ht κ)}
variable (hN : ∀ T k, N ≤ k → ∀ x ∈ (G.obj T).J, (k.factorial : (G.obj T).B) * (G.obj T).δ.dpow (k + 1) x = 0)
include hN
theorem cocJ_cls (Lf Lf' : B.CLift G D) (hz hz') : (cx _).cls (cocJ c N Lf) hz = (cx _).cls (cocJ c N Lf') hz' := by
  obtain ⟨v, hv⟩ := CocCls.exists_v Lf Lf'
  let y : Cn (G ⋙ (B.pdS _ c 1).fn) 1 := fun s => ⟨CocCls.yc Lf Lf' v c N s,
    mem_pdS.2 (dlog_mem _ N (CocCls.sub_one_mem (CocCls.red_Ef hv (s.map' 0 1))))⟩
  exact ((CrystallineSemistableComparison.P.cls_surj _ 2).2.2.1 _ _ hz hz').2 ⟨y, sub_d _ G 1 y _ (CocCls.d_yc hv c N hN)⟩
end
end Core
end CrystallineSemistableComparison.HT.constant_weight_sum_bound
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.HT.constant_weight_sum_bound
open CH Pb GlobalTheory.CompanionTheory
section Core
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {D : E.LineData X} {Λ : Type} [CommRing Λ] (c : Λ →+* b.R) (N : ℕ)
theorem exu_core (D : E.LineData X) (Q : ObjectProperty (Thick ((B.schFn q).cr b ht κ)))
    (hQ : ∀ T, Q T ↔ ∃ a : Spec (CommRingCat.of (T.B ⧸ T.J)) ⟶ D.Y, a ≫ D.f = B.thPt T)
    (hbij : Function.Bijective ((CH.Mor.restrict (B.pdS ((B.schFn q).cr b ht κ) c 1).fn Q.ι).pull 2))
    (hN : ∀ (T : Thick ((B.schFn q).cr b ht κ)) (k : ℕ), N ≤ k → (k.factorial : T.B) = 0) :
    ∃! x, IsFirstChernClassDividedPower (q := q) (b := b) (ht := ht) (κ := κ) D c N x := by
  obtain ⟨Λ₀⟩ := clift_ex Q.ι D (fun T => (hQ _).1 T.property)
  have hz₀ := cocJ_closed c N (G := Q.ι) (fun T k hk x _ => by
    change ((k.factorial : ℕ) : (T.obj).B) * _ = 0
    rw [hN _ k hk, zero_mul]) Λ₀
  obtain ⟨x, hx⟩ := hbij.2 ((CH.cx _).cls _ hz₀)
  refine ⟨x, ?_, ?_⟩
  · intro C _ G Λ₁
    have hG : ∀ T, Q (G.obj T) := fun T => (hQ _).2 ⟨Λ₁.p T, Λ₁.hp T⟩
    have hN' : ∀ T k, N ≤ k → ∀ x ∈ (G.obj T).J, (k.factorial : (G.obj T).B) * (G.obj T).δ.dpow (k + 1) x = 0 :=
      fun T k hk x _ => by rw [hN _ k hk, zero_mul]
    let Λ' : B.CLift G D := CrystallineChernClass.precomp Λ₀ (Q.lift G hG)
    refine ⟨cocJ c N Λ₁, cocJ_closed c N hN' Λ₁, fun _ => rfl, ?_⟩
    rw [cocJ_cls c N hN' Λ₁ Λ' _ (cocJ_closed c N hN' Λ')]
    have e1 : (CH.Mor.restrict (B.pdS ((B.schFn q).cr b ht κ) c 1).fn G).pull 2 x =
        (CH.Mor.restrict (Q.ι ⋙ (B.pdS ((B.schFn q).cr b ht κ) c 1).fn) (Q.lift G hG)).pull 2
          ((CH.Mor.restrict (B.pdS ((B.schFn q).cr b ht κ) c 1).fn Q.ι).pull 2 x) := by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl
    rw [e1, hx]
    rfl
  · intro y hy
    apply hbij.1
    obtain ⟨z, h1, h2, h3⟩ := hy _ Q.ι Λ₀
    obtain rfl : z = cocJ c N Λ₀ := funext fun s => Subtype.ext (h2 s)
    rw [hx, ← h3]
end Core
end CrystallineSemistableComparison.HT.constant_weight_sum_bound
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.HT.constant_weight_sum_bound
open CH Pb GlobalTheory.CompanionTheory
theorem res_bij {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} (hp : p ≠ 0) (D : E.LineData X) (hD : sSup (𝒱D D) = ⊤)
    {Λ : Type} [CommRing Λ] (c : Λ →+* R) (j : ℕ) :
    Function.Bijective ((CH.Mor.restrict (B.pdS (nlFun γ p X q κ) c 1).fn (CrystallineChernClass.Lifts D).ι).pull j) := by
  have hU : Used (⊤ : ObjectProperty (Thick (nlFun γ p X q κ))) := Or.inr ⟨hp, Or.inl rfl⟩
  have h1 : St ⊤ (𝒱D D) ≤ CrystallineChernClass.Lifts (γ := γ) (p := p) (q := q) (κ := κ) D := CrystallineChernClass.st_le_lifts D
  have h1' : CrystallineChernClass.Lifts (γ := γ) (p := p) (q := q) (κ := κ) D ≤ St ⊤ {sSup (𝒱D D)} := fun T _ =>
    ⟨trivial, _, rfl, by rw [hD]; exact CrystallineChernClass.inU_top T⟩
  have b1 := (zar2 ⊤ hU (𝒱D D) (CrystallineChernClass.Lifts D) h1 h1' (fun T T' φ h _ => CrystallineChernClass.lifts_map D φ h) j).2.1 (some 1) none 0 0
  have h2 : St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ (𝒱D D) ≤ St ⊤ {⊤} := fun T _ => ⟨trivial, ⊤, rfl, CrystallineChernClass.inU_top T⟩
  have b2 := (zar ⊤ hU (𝒱D D) {⊤} h2 (by rintro W rfl; rw [hD]) j).2.1 (some 1) none 0 0
  have h3 : CrystallineChernClass.Lifts (γ := γ) (p := p) (q := q) (κ := κ) D ≤ St ⊤ {⊤} := fun T _ => ⟨trivial, ⊤, rfl, CrystallineChernClass.inU_top T⟩
  have hall : ∀ T, St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ {⊤} T := fun T => ⟨trivial, ⊤, rfl, CrystallineChernClass.inU_top T⟩
  exact bij_three _ h3 h1 h2 j (sub_bij (b := nlBase R I γ p) c h1 j b1) (sub_bij (b := nlBase R I γ p) c h2 j b2) hall
end CrystallineSemistableComparison.HT.constant_weight_sum_bound
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.HT.constant_weight_sum_bound
open CH Pb GlobalTheory.CompanionTheory
theorem exu {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (γ : DividedPowers I) (p : ℕ) (hp : p ≠ 0) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* R ⧸ I) (D : E.LineData X) (hD : sSup (𝒱D D) = ⊤) {Λ : Type} [CommRing Λ]
    (c : Λ →+* R) (N : ℕ) (hN : (N.factorial : R) = 0) :
    ∃! x, IsFirstChernClassDividedPower (q := q) (b := nlBase R I γ p) (ht := rfl) (κ := κ) D c N x := by
  have hf : ∀ (T : Thick ((B.schFn q).cr (nlBase R I γ p) rfl κ)) (k : ℕ), N ≤ k → (k.factorial : T.B) = 0 := fun T k hk => by
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hk
    have h0 : (k.factorial : R) = 0 := by rw [hm, Nat.cast_mul, hN, zero_mul]
    have := congrArg T.i h0
    rwa [map_natCast, map_zero] at this
  have hb := res_bij (γ := γ) (q := q) (κ := κ) hp D hD c 2
  let Q : ObjectProperty (Thick ((B.schFn q).cr (nlBase R I γ p) rfl κ)) := CrystallineChernClass.Lifts (γ := γ) (p := p) (q := q) (κ := κ) D
  have hQ : ∀ T, Q T ↔ ∃ a : Spec (CommRingCat.of (T.B ⧸ T.J)) ⟶ D.Y, a ≫ D.f = B.thPt T := fun T => Iff.rfl
  have hb' : Function.Bijective ((CH.Mor.restrict (B.pdS ((B.schFn q).cr (nlBase R I γ p) rfl κ) c 1).fn Q.ι).pull 2) := hb
  exact exu_core (q := q) (b := nlBase R I γ p) (ht := rfl) (κ := κ) c N D Q hQ hb' hf
end CrystallineSemistableComparison.HT.constant_weight_sum_bound
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
namespace CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem firstChern_compatible_family {O : Type} [CommRing O] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* OC l)
    (D : E.LineData X) (hD : sSup (Pb.𝒱D D) = ⊤) :
    ∃ x : ∀ n, H (B.pdS (B.Lc (B.schFn q) κ false n) ((base l).cris n) 1).fn 2,
      (∀ n, constant_weight_sum_bound.IsFirstChernClassDividedPower (q := q) (b := B.bs l false n) (ht := rfl) (κ := B.κb κ false n) D ((base l).cris n) (l * n) (x n)) ∧
      ∀ n, (pdOm (CrystallineSemistableComparison.SH.redM (B.schFn q) κ false n) (RingHom.id _) (B.red_cris _ n.le_succ) 1).pull 2 (x (n + 1)) = x n := by
  have ex : ∀ n, ∃! x, constant_weight_sum_bound.IsFirstChernClassDividedPower (q := q) (b := B.bs l false n) (ht := rfl) (κ := B.κb κ false n) D
      ((base l).cris n) (l * n) x := fun n =>
    constant_weight_sum_bound.exu (B.DD false (base l) n) l (Fact.out : l.Prime).ne_zero q (B.κb κ false n) D hD
      ((base l).cris n) (l * n) (GlobalTheory.CompanionTheory.FirstChernClassFactorial.factorial_acr n _ le_rfl)
  choose x hx hu using ex
  exact ⟨x, hx, fun n => hu n _ (constant_weight_sum_bound.isFirstChernJ_base_change (b := B.bs l false (n + 1)) (b' := B.bs l false n) ((base l).red n.le_succ) rfl
    (B.dd_red false _ n.le_succ) (Ideal.quotientMap _ _ (B.red_le false n.le_succ)) (B.red_κb κ false n.le_succ) (fun _ _ _ => rfl)
    _ _ (B.red_cris _ n.le_succ) D (Nat.mul_le_mul_left l n.le_succ) (fun j hj => GlobalTheory.CompanionTheory.FirstChernClassFactorial.factorial_acr n j hj)
    (x (n + 1)) (hx (n + 1)))⟩
end CrystallineSemistableComparison.HT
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem solution (M : Model l K) (D : E.LineData M.X) (hD : sSup (Pb.𝒱D D) = ⊤) : ∃ x : Fam M 1 2, IsFirstChernClassInFamily D x ∧ Comp x := by
  exact firstChern_compatible_family M.p (okToOC l K) D hD
