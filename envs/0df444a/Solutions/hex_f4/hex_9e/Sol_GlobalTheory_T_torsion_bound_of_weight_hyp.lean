-- Prove2me | solution 1 for GlobalTheory.T.torsion_bound_of_weight_hyp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:01:21.507547+00:00
-- url     : https://prove2.me/submissions/1bbd1eb7-8024-4c99-82a9-b8d5c8abf2e3

import Mathlib
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHyp
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHypStatement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Theorems.hex_a0.hex_eb.Thm_Formalism_MainNotions_LocalSituation_Mxi_anti
import Theorems.hex_12.hex_c1.Thm_GlobalTheory_AinfCont_continuous_orbit_tensor_Qab
import Theorems.hex_8e.hex_2f.Thm_GlobalTheory_Cyc_GradedTorsion_of_basis
import Theorems.hex_34.hex_8b.Thm_GlobalTheory_InvariantLift_lift_lev
import Theorems.hex_b1.hex_c6.Thm_GlobalTheory_T_exists_continuous_galoisLatticeMatrix_integral
import Theorems.hex_fa.hex_13.Thm_GlobalTheory_T_exists_decompletion_frame_of_lattice
import Theorems.hex_a4.hex_8f.Thm_GlobalTheory_T_exists_hodgeTateBasis_of_crystalline_over_Ks
import Theorems.hex_45.hex_a1.Thm_GlobalTheory_ThetaTie_nonempty_thetaL
import Theorems.hex_98.hex_cd.Thm_GlobalTheory_TorsLL_Gj_anti
import Theorems.hex_5f.hex_3c.Thm_GlobalTheory_TorsLL_compact_Gj
import Theorems.hex_2d.hex_80.Thm_GlobalTheory_TorsLL_exact_iQ_pQ
import Theorems.hex_d3.hex_47.Thm_GlobalTheory_TorsLL_free_finite
import Theorems.hex_c6.hex_19.Thm_GlobalTheory_TorsLL_iQ_equiv
import Theorems.hex_1a.hex_62.Thm_GlobalTheory_TorsLL_iQ_injective
import Theorems.hex_9c.hex_4d.Thm_GlobalTheory_TorsLL_pQ_equiv
import Theorems.hex_fd.hex_17.Thm_GlobalTheory_TorsLL_pQ_surjective
import Theorems.hex_2c.hex_4a.Thm_GlobalTheory_TorsLL_tors_descend
import Theorems.hex_e5.hex_22.Thm_GlobalTheory_TorsLL_vdeg_eq
import Theorems.hex_1b.hex_48.Thm_GlobalTheory_XiQuotient_tensor_quotient_torsionFree_complete
import Theorems.hex_bf.hex_37.Thm_GlobalTheory_torsKilledBy_devissage
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Topology Filter TensorProduct Matrix
namespace GlobalTheory.Cyc.GradedTorsion
variable {l : ℕ} [Fact l.Prime]
theorem torsion_killed : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (M0 h0 : ℕ) (i : ℤ) (hle : Gj K (mN l s (M0 + h0)) ≤ GK K), HypW S E T M0 h0 → letI := zlMod LL T; letI : TopologicalSpace (TensorProduct ℤ_[l] ↥T.L.T (Qab (AinfSub l) (xiU (D.locA l)) i (i + 1))) := (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _; TorsKilledBy (repQ (D.locA l) (Gj K (mN l s (M0 + h0))) ((actTZ LL T).comp (Subgroup.inclusion hle)) i (i + 1)) (l : ℤ_[l]) ((l : ℤ_[l]) ^ (2 + max 1 (rI l (mN l s (M0 + h0)) (Jset S T) i))) := by
  intro D HW F h7 l _ K s LL h S E T M0 h0 i hle hW
  have hsm : s ≤ mN l s (M0 + h0) := by unfold mN; omega
  have hlev : Lev l (mN l s (M0 + h0)) :=
    ⟨le_trans h.1 hsm, fun h2 => le_trans (h.2.1 h2) hsm⟩
  have h1 := (GlobalTheory.T.exists_continuous_galoisLatticeMatrix_integral l K LL T).1
  refine h1.elim fun d h1 => h1.elim fun M h1 => h1.elim fun A hM => ?_
  have h2 := GlobalTheory.T.exists_decompletion_frame_of_lattice D HW F l K s LL h T M0 h0 hW d M A hM
  refine h2.elim fun Dm h2 => h2.elim fun U h2 => h2.elim fun g hD => ?_
  have h3 := GlobalTheory.T.exists_hodgeTateBasis_of_crystalline_over_Ks D HW F h7 l K s LL h T hW.1 d M A hM _ hsm
  refine Exists.elim hM fun b hb => ?_
  exact @of_basis l _ (D.loc l) (D.locA l) K _ _ (zlMod LL T) _ hlev
    ((actTZ LL T).comp (Subgroup.inclusion hle)) i _ h3.1 d M U b
    (fun σ => hb.1 (Subgroup.inclusion hle σ)) Dm g hD.1 h3.2
end GlobalTheory.Cyc.GradedTorsion
end
end
section
noncomputable section
namespace GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
theorem invariants_lift : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm5 D → adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (a e b : ℤ) (j : ℕ) (hle : Gj K j ≤ GK K), s ≤ j → a ≤ e → e ≤ b → IsCrysOn S S.W.GKs T → ∀ p : Qab (AinfSub l) (xiU (D.locA l)) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU (D.locA l)) a e, (∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) → letI := zlMod LL T; ∀ z : (TensorProduct ℤ_[l] ↥T.L.T (Qab (AinfSub l) (xiU (D.locA l)) a e)), (∀ g, (repQ (D.locA l) (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) a e) g z = z) → ∃ (k : ℕ) (x : (TensorProduct ℤ_[l] ↥T.L.T (Qab (AinfSub l) (xiU (D.locA l)) a b))), (∀ g, (repQ (D.locA l) (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) a b) g x = x) ∧ LinearMap.lTensor ↥T.L.T p x = (l : ℤ_[l]) ^ k • z :=
  fun D HW _ h5 h7 l _ K s LL h T a e b j hle hsj hae heb hcr p hp =>
    lift_lev (D.locA l) (D.locT l) (GlobalTheory.ThetaTie.nonempty_thetaL D l) (HW l) K s LL h T a e b j hle hsj hae heb
      (h5 l (lev K j)) (h7 l (lev K j)) hcr p hp
end GlobalTheory.InvariantLift
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.xiQuotient_invariants_lift_rationally : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm5 D → adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (a e b : ℤ) (j : ℕ) (hle : Gj K j ≤ GK K), s ≤ j → a ≤ e → e ≤ b → IsCrysOn S S.W.GKs T → ∀ p : Qab (AinfSub l) (xiU (D.locA l)) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU (D.locA l)) a e, (∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) → letI := zlMod LL T; ∀ z : (TensorProduct ℤ_[l] ↥T.L.T (Qab (AinfSub l) (xiU (D.locA l)) a e)), (∀ g, (repQ (D.locA l) (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) a e) g z = z) → ∃ (k : ℕ) (x : (TensorProduct ℤ_[l] ↥T.L.T (Qab (AinfSub l) (xiU (D.locA l)) a b))), (∀ g, (repQ (D.locA l) (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) a b) g x = x) ∧ LinearMap.lTensor ↥T.L.T p x = (l : ℤ_[l]) ^ k • z := by
  first | exact @GlobalTheory.InvariantLift.invariants_lift | exact GlobalTheory.InvariantLift.invariants_lift | (intros; apply GlobalTheory.InvariantLift.invariants_lift <;> assumption)
end
section
noncomputable section
namespace Formalism.BasicNotions
open Loc NNReal
namespace Loc
variable (l : ℕ) [Fact l.Prime]
end Loc
end Formalism.BasicNotions
end
end
section
noncomputable section
namespace Formalism.BasicNotions
open Loc
namespace LocAinf
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
theorem ζ2_prim : IsPrimitiveRoot (AI.ζ 2) (l ^ 2) := by
  have hnot : ¬ AI.ζ 2 ^ l ^ 1 = 1 := by
    rw [pow_one, AI.ζ_succ 1]
    exact AI.ζ_one
  have hfin : AI.ζ 2 ^ l ^ (1 + 1) = 1 := by
    rw [show l ^ (1 + 1) = l * l by ring, pow_mul, AI.ζ_succ 1, AI.ζ_succ 0, AI.ζ_zero]
  have h := orderOf_eq_prime_pow hnot hfin
  rw [show (1 + 1 : ℕ) = 2 from rfl] at h
  rw [← h]
  exact IsPrimitiveRoot.orderOf _
end LocAinf
end Formalism.BasicNotions
end
end
section
noncomputable section
namespace Formalism.BasicNotions
open Loc
namespace LocAinf
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
theorem ε_ne_one : AI.ε ≠ 1 := by
  classical
  intro hε
  have h2 := AI.ε_coeff 2
  rw [hε, map_one, ← map_one (Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)})), eq_comm,
    Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h2
  obtain ⟨b, hb⟩ := h2
  have hprim := AI.ζ2_prim
  have hev := Polynomial.eval_one_cyclotomic_prime_pow (R := OC l) (p := l) 1
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
  set s := primitiveRoots (l ^ 2) (OC l)
  have hfac : ∀ μ ∈ s, ∃ c, 1 - μ = (1 - AI.ζ 2) * c := by
    intro μ hμ
    have hμ' := (mem_primitiveRoots (pow_pos (Fact.out : l.Prime).pos 2)).mp hμ
    obtain ⟨i, -, rfl⟩ := hprim.eq_pow_of_pow_eq_one hμ'.pow_eq_one
    refine ⟨∑ j ∈ Finset.range i, AI.ζ 2 ^ j, ?_⟩
    linear_combination geom_sum_mul (AI.ζ 2) i
  let c : OC l → OC l := fun μ => if h : μ ∈ s then Classical.choose (hfac μ h) else 0
  have hc : ∀ μ ∈ s, 1 - μ = (1 - AI.ζ 2) * c μ := by
    intro μ hμ
    simp only [c, dif_pos hμ]
    exact Classical.choose_spec (hfac μ hμ)
  rw [Finset.prod_congr rfl hc, Finset.prod_mul_distrib, Finset.prod_const] at hev
  have hcard : s.card = l * (l - 1) := by
    rw [hprim.card_primitiveRoots, show l ^ 2 = l ^ (1 + 1) by ring,
      Nat.totient_prime_pow_succ (Fact.out : l.Prime), pow_one]
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hN : 2 ≤ s.card := by
    rw [hcard]
    have : 1 ≤ l - 1 := by omega
    nlinarith
  have h1 : 1 - AI.ζ 2 = -b * ((l : ℕ) : OC l) := by linear_combination hb
  rw [h1, mul_pow, show s.card = (s.card - 2) + 2 by omega, pow_add, pow_add] at hev
  have hl0 : ((l : ℕ) : OC l) ≠ 0 := by
    intro h0
    apply OC_l_not_unit l
    have := congrArg (fun x : OC l => (x : PadicComplex l)) h0
    simp at this
    exact absurd this (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  apply OC_l_not_unit l
  refine isUnit_iff_exists_inv.mpr ⟨(-b) ^ (s.card - 2 + 2) *
    ((l : ℕ) : OC l) ^ (s.card - 2) * ∏ μ ∈ s, c μ, ?_⟩
  apply mul_left_cancel₀ hl0
  linear_combination hev
end LocAinf
end Formalism.BasicNotions
end
end
section
noncomputable section
namespace Formalism.BasicNotions
open Loc
namespace LocAinf
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
end LocAinf
end Formalism.BasicNotions
end
end
section
noncomputable section
namespace Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [local instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
section AinfC
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
end AinfC
end Formalism.MainNotions.LocalSituation
end
end
section
noncomputable section
namespace Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [local instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
section AinfC
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
end AinfC
end Formalism.MainNotions.LocalSituation
end
end
section
noncomputable section
namespace Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [local instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
section AinfC
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
end AinfC
end Formalism.MainNotions.LocalSituation
end
end
section
noncomputable section
namespace Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [local instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
section AinfC
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
end AinfC
end Formalism.MainNotions.LocalSituation
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
namespace GlobalTheory.TorsLL
variable {l : ℕ} [Fact l.Prime]
theorem tors_induction {P : LocPrime l} (AI : LocAinf l P) (G : Subgroup (GQ l)) [CompactSpace ↥G]
    (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T]
    (ρ : ↥G →* (T →ₗ[ℤ_[l]] T)) (c : ℤ → ℕ)
    (hcont : ∀ a b : ℤ, a ≤ b →
      letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
      ∀ x, Continuous fun g => repQ AI G ρ a b g x)
    (hinv : ∀ a e b : ℤ, a ≤ e → e ≤ b →
      ∀ p : Qab (AinfSub l) (xiU AI) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e,
      (∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) →
      ∀ z : (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a e)), (∀ g, repQ AI G ρ a e g z = z) →
        ∃ (k : ℕ) (x : (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b))), (∀ g, repQ AI G ρ a b g x = x) ∧
          LinearMap.lTensor T p x = (l : ℤ_[l]) ^ k • z)
    (hC : ∀ i : ℤ,
      letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) i (i + 1))) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
      TorsKilledBy (repQ AI G ρ i (i + 1)) (l : ℤ_[l]) ((l : ℤ_[l]) ^ c i))
    (a : ℤ) (n : ℕ) :
    letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a (a + n + 1))) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
    TorsKilledBy (repQ AI G ρ a (a + n + 1)) (l : ℤ_[l])
      ((l : ℤ_[l]) ^ ∑ i ∈ Finset.Ico a (a + n + 1), c i) := by
  induction n with
  | zero =>
    have e : a + ((0 : ℕ) : ℤ) + 1 = a + 1 := by simp
    rw [e]
    have e2 : Finset.Ico a (a + 1) = {a} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [e2, Finset.sum_singleton]
    exact hC a
  | succ n ih =>
    have e : a + ((n + 1 : ℕ) : ℤ) + 1 = (a + n + 1) + 1 := by push_cast; ring
    rw [e]
    generalize hb : a + n + 1 = b at ih ⊢
    have hab : a ≤ b := by omega
    have hb1 : b ≤ b + 1 := by omega
    have e2 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [e2, Finset.sum_insert (by simp)]
    have hae := Mxi_anti (xiOK AI) hab
    have heb := Mxi_anti (xiOK AI) hb1
    obtain ⟨_, _⟩ := GlobalTheory.XiQuotient.tensor_quotient_torsionFree_complete l P AI a (b + 1) (hab.trans hb1) T
    obtain ⟨_, _⟩ := GlobalTheory.XiQuotient.tensor_quotient_torsionFree_complete l P AI b (b + 1) hb1 T
    obtain ⟨_, _⟩ := GlobalTheory.XiQuotient.tensor_quotient_torsionFree_complete l P AI a b hab T
    exact GlobalTheory.torsKilledBy_devissage l ↥G _ _ _ (repQ AI G ρ a (b + 1)) (repQ AI G ρ b (b + 1)) (repQ AI G ρ a b)
      (LinearMap.lTensor T (iQ (b + 1) hae))
      (LinearMap.lTensor T (pQ a heb)) _ _
      (Module.Flat.lTensor_preserves_injective_linearMap _ (iQ_injective _ hae))
      (LinearMap.lTensor_surjective _ (pQ_surjective a heb))
      (lTensor_exact _ (exact_iQ_pQ hae heb) (pQ_surjective a heb))
      (fun g x => iQ_equiv ρ _ _ hae g x) (fun g x => pQ_equiv ρ _ _ heb g x)
      (hcont a (b + 1) (hab.trans hb1))
      (hinv a b (b + 1) hab hb1 (pQ a heb) (fun _ => rfl))
      (hC b) ih
end GlobalTheory.TorsLL
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
namespace GlobalTheory.TorsLL
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
theorem tors_combine {P : LocPrime l} (AI : LocAinf l P) (K : FinExt l) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) (G : Subgroup (GQ l)) (hle : Gj K i ≤ G) (hle' : Gj K j ≤ G)
    (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T]
    (ρ : ↥G →* (T →ₗ[ℤ_[l]] T)) (c : ℤ → ℕ)
    (hcont : ∀ a b : ℤ, a ≤ b →
      letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
      ∀ x, Continuous fun g => repQ AI (Gj K j) (ρ.comp (Subgroup.inclusion hle')) a b g x)
    (hinv : ∀ a e b : ℤ, a ≤ e → e ≤ b →
      ∀ p : Qab (AinfSub l) (xiU AI) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e,
      (∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) →
      ∀ z : (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a e)),
        (∀ g, repQ AI (Gj K j) (ρ.comp (Subgroup.inclusion hle')) a e g z = z) →
        ∃ (k : ℕ) (x : (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b))),
          (∀ g, repQ AI (Gj K j) (ρ.comp (Subgroup.inclusion hle')) a b g x = x) ∧
          LinearMap.lTensor T p x = (l : ℤ_[l]) ^ k • z)
    (hC : ∀ e : ℤ,
      letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) e (e + 1))) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
      TorsKilledBy (repQ AI (Gj K j) (ρ.comp (Subgroup.inclusion hle')) e (e + 1)) (l : ℤ_[l])
        ((l : ℤ_[l]) ^ c e))
    (a b : ℤ) (hab : a < b) (N : ℕ) (hN : N = j - i + ∑ e ∈ Finset.Ico a b, c e) :
    letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
    TorsKilledBy (repQ AI (Gj K i) (ρ.comp (Subgroup.inclusion hle)) a b) (l : ℤ_[l])
      ((l : ℤ_[l]) ^ N) := by
  subst hN
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n + 1 := ⟨(b - a - 1).toNat, by omega⟩
  have := compact_Gj K j
  have key := tors_induction AI (Gj K j) T (ρ.comp (Subgroup.inclusion hle')) c hcont hinv hC a n
  exact @tors_descend l _ P AI K i j hi hij G hle hle' T _ _ ρ a _ _ (_) key
end GlobalTheory.TorsLL
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
namespace GlobalTheory.TorsLL
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
theorem torsion_bound_at_level : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm5 D → adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (M0 h0 : ℕ) (a b : ℤ) (hle : Gj K s ≤ GK K), a < b → HypW S E T M0 h0 → letI := zlMod LL T; letI : TopologicalSpace (TensorProduct ℤ_[l] ↥T.L.T (Qab (AinfSub l) (xiU (D.locA l)) a b)) := (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _; TorsKilledBy (repQ (D.locA l) (Gj K s) ((actTZ LL T).comp (Subgroup.inclusion hle)) a b) (l : ℤ_[l]) ((l : ℤ_[l]) ^ cLL l (mN l s (M0 + h0)) (vdegMs S (mN l s (M0 + h0))) (Jset S T) a b) := by
  intro D HW F h5 h7 l _ K s LL h S E T M0 h0 a b hle hab hW
  have hsm : s ≤ mN l s (M0 + h0) := by unfold mN; omega
  have hc : cLL l (mN l s (M0 + h0)) (vdegMs S (mN l s (M0 + h0))) (Jset S T) a b =
      mN l s (M0 + h0) - s + ∑ e ∈ Finset.Ico a b, (2 + max 1 (rI l (mN l s (M0 + h0)) (Jset S T) e)) := by
    rw [cLL, vdeg_eq D HW K s LL h _ hsm]
  have hle' := (Gj_anti K hsm).trans hle
  obtain ⟨hfree, hfin⟩ := free_finite K LL T
  have hC := fun i : ℤ => GlobalTheory.Cyc.GradedTorsion.torsion_killed D HW F h7 l K s LL h T M0 h0 i hle' hW
  have hcont := fun a b : ℤ => GlobalTheory.AinfCont.continuous_orbit_tensor_Qab D HW F l K s LL h T a b _ hle'
  have hinv := fun (a e b : ℤ) (hae : a ≤ e) (heb : e ≤ b) =>
    GlobalTheory.T.xiQuotient_invariants_lift_rationally D HW F h5 h7 l K s LL h T a e b _ hle' hsm hae heb hW.1
  exact @tors_combine l _ _ (D.locA l) K _ _ h.1 hsm (GK K) hle hle' _ _ (zlMod LL T) hfree hfin
    (actTZ LL T) _ hcont hinv hC a b hab _ hc
end GlobalTheory.TorsLL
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm5 D → adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (M0 h0 : ℕ) (a b : ℤ) (hle : Gj K s ≤ GK K), a < b → HypW S E T M0 h0 → letI := zlMod LL T; letI : TopologicalSpace (TensorProduct ℤ_[l] ↥T.L.T (Qab (AinfSub l) (xiU (D.locA l)) a b)) := (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _; TorsKilledBy (repQ (D.locA l) (Gj K s) ((actTZ LL T).comp (Subgroup.inclusion hle)) a b) (l : ℤ_[l]) ((l : ℤ_[l]) ^ cLL l (mN l s (M0 + h0)) (vdegMs S (mN l s (M0 + h0))) (Jset S T) a b) := by
  first | exact @GlobalTheory.TorsLL.torsion_bound_at_level | exact GlobalTheory.TorsLL.torsion_bound_at_level | (intros; apply GlobalTheory.TorsLL.torsion_bound_at_level <;> assumption)
