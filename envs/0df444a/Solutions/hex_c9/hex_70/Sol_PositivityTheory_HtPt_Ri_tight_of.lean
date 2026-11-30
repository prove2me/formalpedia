-- Prove2me | solution 1 for PositivityTheory.HtPt.Ri.tight_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:19.999127+00:00
-- url     : https://prove2.me/submissions/1b42b8f6-95f3-40b5-867b-1396f4d4b1e3

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_72.hex_27.Def_ReciprocityTheory_DualLattices_SqIdeal
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_15.hex_d1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiEasy
import Definitions.hex_25.hex_b1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfSurj
import Theorems.hex_ef.hex_7d.Thm_PositivityTheory_HtPt_Ri_hasLen_of_surj
import Theorems.hex_2a.hex_4c.Thm_PositivityTheory_HtPt_Ri_mem_span_alg
import Theorems.hex_74.hex_43.Thm_PositivityTheory_HtPt_Ri_teich_mod_p
import Theorems.hex_b1.hex_f8.Thm_PositivityTheory_HtPt_Ri_add_nsmul_mem
import Theorems.hex_e0.hex_1f.Thm_PositivityTheory_HtPt_Ri_add_zero_mem
import Theorems.hex_48.hex_aa.Thm_PositivityTheory_HtPt_Ri_alg_mem_pInt
import Theorems.hex_f0.hex_76.Thm_PositivityTheory_HtPt_Ri_val_add_mem
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_0b.hex_ed.Thm_ReciprocityTheory_PGsh_Up_mem_aug
import Theorems.hex_7c.hex_66.Thm_ReciprocityTheory_PGsh_Up_u3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri
namespace PositivityTheory.HtPt.Ri
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] (hv : v.Integers R)
    (hpv : v (p : C) < 1) (AA : HopfOrder (C := C) R (ZMod p))
    (hg : ∃ g ∈ AA.carrier, g 0 = 0 ∧ g 1 = p) :
    IsTight v p AA.carrier ∧ ∀ K, GenAF p AA.carrier K := by
  obtain ⟨x, ω, δ, hx, hx0, hωp, hωc, hxω, -, hδ, hA, hI, hI2, hcol⟩ := u3 p C v R hv hpv AA
  have hp2 := hp.out.two_le
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  obtain ⟨r1, hr1⟩ := AA.le_int hx 1
  have hxI : x ∈ augIdeal AA.carrier := (mem_aug _ _).2 ⟨hx, hx0⟩
  have hxl : ∀ a : ZMod p, x a - algebraMap R C r1 * (a.val : C) ∈ pInt (C := C) R p := by
    intro a
    have := Submodule.smul_mem _ r1 (teich_mod_p p hv (hωp a) a.val (hωc a))
    convert this using 1
    rw [hxω a, Algebra.smul_def, hr1]; ring
  have hl : (fun a : ZMod p => (a.val : C)) ∈ linFun (C := C) R p (ZMod p) := by
    refine ⟨fun a => ⟨a.val, map_natCast _ _⟩, fun a b => ?_⟩
    have := alg_mem_pInt (C := C) p (val_add_mem (R := R) p a b)
    simpa only [map_sub, map_natCast] using this
  have hxadd : x ∈ addFun (C := C) R p (ZMod p) := by
    intro a b
    have := Submodule.add_mem _
      (Submodule.sub_mem _ (Submodule.sub_mem _ (hxl (a + b)) (hxl a)) (hxl b))
      (Submodule.smul_mem _ r1 (hl.2 a b))
    convert this using 1
    rw [Algebra.smul_def]; ring
  have hev : ∀ f ∈ augIdeal AA.carrier, f 1 ∈ Submodule.span R {algebraMap R C r1} := by
    have : augIdeal AA.carrier ≤ (Submodule.span R {algebraMap R C r1}).comap
        (LinearMap.proj (R := R) (φ := fun _ : ZMod p => C) 1) := by
      rw [hI, Submodule.span_le]
      rintro _ ⟨j, hj, -, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨r1 ^ (j - 1), ?_⟩
      simp only [LinearMap.proj_apply, Pi.pow_apply, Algebra.smul_def, map_pow, hr1]
      rw [← pow_succ]; congr 1; omega
    exact fun f hf => this hf
  have hpr : pInt (C := C) R p ≤ Submodule.span R {algebraMap R C r1} := by
    obtain ⟨g, hg, hg0, hg1⟩ := hg
    rw [pInt, Submodule.span_le, Set.singleton_subset_iff, ← hg1]
    exact hev g ((mem_aug _ _).2 ⟨hg, hg0⟩)
  constructor
  · refine ⟨v (algebraMap R C r1), _, v (algebraMap R C δ), ?_, hcol, ?_, ?_, ?_⟩
    · refine hasLen_of_surj ((Submodule.mkQ _) ∘ₗ LinearMap.toSpanSingleton R _ ⟨_, hl⟩) ?_ r1 ?_
      · intro y
        obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.mkQ_surjective _ y
        obtain ⟨r, hr⟩ := hf.1 1
        refine ⟨r, Eq.symm ((Submodule.Quotient.eq _).2 ?_)⟩
        refine Submodule.mem_sup_right (T := pFun R p (ZMod p)) fun a _ => ?_
        have := add_nsmul_mem hf.2 1 a.val
        rw [nsmul_one, ZMod.natCast_zmod_val, ← hr, mul_comm] at this
        simpa [Algebra.smul_def] using this
      · ext r
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.subtype_apply, Submodule.coe_smul]
        constructor
        · intro h
          obtain ⟨g, hg, k, hk, e⟩ := Submodule.mem_sup.1 h
          have e1 : g 1 + k 1 = algebraMap R C r := by
            have := congrFun e 1
            simpa only [Pi.add_apply, Pi.smul_apply, Algebra.smul_def, ZMod.val_one, Nat.cast_one,
              mul_one] using this
          apply mem_span_alg hv
          obtain ⟨r0, hr0⟩ := AA.le_int hg.1 0
          have h1 := hev (g - r0 • 1) ((mem_aug _ _).2
            ⟨Submodule.sub_mem _ hg.1 (Submodule.smul_mem _ _ AA.one_mem), by
              simp [Algebra.smul_def, hr0]⟩)
          have h2 := Submodule.add_mem _ (Submodule.add_mem _ h1 (hpr (add_zero_mem hg.2)))
            (hpr (hk 1 trivial))
          convert h2 using 1
          simp [← e1, Algebra.smul_def, hr0]
        · intro h
          obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 h
          rw [mul_smul]
          refine Submodule.smul_mem _ _ (Submodule.mem_sup.2 ⟨x, ⟨hx, hxadd⟩,
            (r1 • fun a : ZMod p => (a.val : C)) - x, fun a _ => ?_, by abel⟩)
          have := Submodule.neg_mem _ (hxl a)
          simpa [Algebra.smul_def] using this
    · have htop : ⊤ ≤ Submodule.span C (Set.range fun j : Fin p => x ^ (j : ℕ)) := by
        obtain ⟨B, hB, hAB⟩ := AA.lat
        intro u _
        have : u = ∑ j, (B⁻¹ *ᵥ u) j • fun i => B i j := by
          conv_lhs => rw [← Matrix.one_mulVec u, ← Matrix.mul_nonsing_inv B hB,
            ← Matrix.mulVec_mulVec]
          funext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
          rfl
        rw [this]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        apply Submodule.span_subset_span R C
        rw [← hA, hAB]
        exact Submodule.subset_span ⟨j, rfl⟩
      let b := basisOfTopLeSpanOfCardEqFinrank _ htop (by simp)
      have hb : ∀ j : Fin p, b j = x ^ (j : ℕ) := fun j => by simp [b]
      let φ : (ZMod p → C) →ₗ[R] C := (b.coord ⟨1, by omega⟩).restrictScalars R
      have hφ1 : φ x = 1 := by
        have := hb ⟨1, by omega⟩
        rw [pow_one] at this
        simp [φ, ← this]
      have hφ2 : ∀ j, 2 ≤ j → j < p → φ (x ^ j) = 0 := by
        intro j h1 h2
        have := hb ⟨j, h2⟩
        simp only [φ, LinearMap.restrictScalars_apply]
        rw [← this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro h
        have := congrArg Fin.val h
        simp at this; omega
      have hδx : (fun a => algebraMap R C δ * x a) = δ • x := by
        funext a; simp [Algebra.smul_def]
      refine hasLen_of_surj ((Submodule.mkQ _) ∘ₗ LinearMap.toSpanSingleton R _ ⟨_, hxI⟩) ?_ δ ?_
      · intro y
        obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.mkQ_surjective _ y
        have hle : augIdeal AA.carrier ≤
            Submodule.span R {x} ⊔ sqIdeal (augIdeal AA.carrier) := by
          rw [hI2, hI, Submodule.span_le]
          rintro _ ⟨j, hj, hj', rfl⟩
          by_cases h1 : j = 1
          · rw [h1, pow_one]
            exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
          · exact Submodule.mem_sup_right
              (Submodule.subset_span (Or.inr ⟨j, by omega, hj', rfl⟩))
        obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hle hf)
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
        refine ⟨r, Eq.symm ((Submodule.Quotient.eq _).2 ?_)⟩
        change f - r • x ∈ sqIdeal (augIdeal AA.carrier)
        rw [← e, add_sub_cancel_left]; exact hz
      · ext r
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.subtype_apply, Submodule.coe_smul]
        constructor
        · intro h
          have hle : sqIdeal (augIdeal AA.carrier) ≤
              (Submodule.span R {algebraMap R C δ}).comap φ := by
            rw [hI2, Submodule.span_le]
            rintro _ (rfl | ⟨j, h1, h2, rfl⟩)
            · rw [hδx]
              change φ (δ • x) ∈ Submodule.span R {algebraMap R C δ}
              rw [map_smul, hφ1, Algebra.smul_def, mul_one]
              exact Submodule.mem_span_singleton_self _
            · change φ (x ^ j) ∈ Submodule.span R {algebraMap R C δ}
              rw [hφ2 j h1 h2]; exact Submodule.zero_mem _
          have := hle h
          rw [Submodule.mem_comap, map_smul, hφ1, Algebra.smul_def, mul_one] at this
          exact mem_span_alg hv this
        · intro h
          obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 h
          rw [mul_smul, hI2, ← hδx]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
    · rw [hr1, ← pow_mul, ZMod.card, Nat.div_mul_cancel (Nat.even_mul_pred_self p).two_dvd]
    · rw [hδ, ← pow_mul, ← pow_mul, ZMod.card,
        Nat.div_mul_cancel (Nat.even_mul_pred_self p).two_dvd, mul_comm]
  · intro K g hg
    by_cases hK : ∀ k ∈ K, k = 0
    · have hxK : x ∈ afFun p (invFun AA.carrier K) :=
        ⟨⟨hx, fun a k hk => by rw [hK k hk, add_zero]⟩, hxadd⟩
      have hg1 := hg.1
      rw [hA] at hg1
      refine (Submodule.span_le.2 ?_) hg1
      rintro _ ⟨j, rfl⟩
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin hxK) _
    · push Not at hK
      obtain ⟨k, hk, hk0⟩ := hK
      obtain ⟨r, hr⟩ := AA.le_int hg.1 0
      have : g = algebraMap R (ZMod p → C) r := by
        funext a
        have ha : a ∈ K := by
          have := K.nsmul_mem hk (a * k⁻¹).val
          rwa [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hk0] at this
        have := hg.2 0 a ha
        rw [zero_add] at this
        rw [this, ← hr]; rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
end PositivityTheory.HtPt.Ri
