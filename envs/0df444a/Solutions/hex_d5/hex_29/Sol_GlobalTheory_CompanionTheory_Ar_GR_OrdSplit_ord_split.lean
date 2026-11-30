-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.OrdSplit.ord_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:16:50.516409+00:00
-- url     : https://prove2.me/submissions/4dd85958-0fc7-4acc-b33e-1f15f1a13474

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_b0.hex_0c.Def_ReciprocityTheory_DualLattices_FourierMapSmulLambdaWeight
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsAddCharactersStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_ce.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrderPSquaredExtremalColength
import Theorems.hex_0e.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdSplit_indicator_mem
import Theorems.hex_99.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdSplit_eq_of_le_of_hasColen
import Theorems.hex_75.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdSplit_intFun_eq_span
import Theorems.hex_fb.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdSplit_exists_hasColen_tens
import Theorems.hex_db.hex_0b.Thm_GlobalTheory_T_hopf_order_contains_add_characters
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_ab.hex_82.Thm_ReciprocityTheory_PGsh_L2_valuation_det_eq_of_span_eq_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
import Theorems.hex_09.hex_4a.Thm_ReciprocityTheory_PGsh_Up_hasColen_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], (∀ x : N, p • x = 0) → Fintype.card N = p ^ 2 → ∀ AA : HopfOrder (C := C) R N, ∀ cN, HasColen R v AA.carrier cN → cN ^ 2 = v (p : C) ^ (p ^ 2) → (∃ t : N, ∃ g ∈ AA.carrier, v (g t - g 0) = 1) → ∃ e : ZMod p × ZMod p ≃+ N, AA.carrier.map (LinearMap.funLeft R C (e : ZMod p × ZMod p → N)) = tens (Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C) (x : (ZMod p)) => ψ x)) (intFun R (ZMod p)) := by
  intro p _ C _ _ _ v R _ _ hv hp N _ _ _ hN hcard AA cN hcol hcN ⟨t, g, hg, ht⟩
  have hp0 : (p : C) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hv0 : v (p : C) ≠ 0 := (Valuation.ne_zero_iff v).2 hp0
  have hpp : p ^ 2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hcN0 : cN ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hcN
    exact pow_ne_zero _ hv0 hcN.symm
  set K := nearZero v AA with hKdef
  have htK : t ∉ K := by
    intro h
    have h1 := h g hg
    rw [ht] at h1
    exact lt_irrefl _ h1
  have hcoset : ∀ y : N, (fun x => Set.indicator (K : Set N) (1 : N → C) (x + y)) ∈ AA.carrier :=
    fun y => translate_mem AA y (indicator_mem hv AA)
  have hKne : ∃ k ∈ K, k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hint : intFun R N ≤ AA.carrier := by
      rw [intFun_eq_span, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have h1 := hcoset (-j)
      have h2 : (fun x => Set.indicator (K : Set N) (1 : N → C) (x + -j)) =
          fun x => (1 : Matrix N N C) x j := by
        funext x
        by_cases hx : x = j
        · subst hx
          simp [K.zero_mem]
        · have hx' : x + -j ∉ (K : Set N) := by
            intro h
            exact hx (by simpa [add_neg_eq_zero] using hcon _ h)
          rw [Set.indicator_of_notMem hx', Matrix.one_apply_ne hx]
      rw [h2] at h1
      exact h1
    have heq : AA.carrier = intFun R N := le_antisymm AA.le_int hint
    obtain ⟨B, hB, hBc⟩ := hcol
    have h1 := valuation_det_eq_of_span_eq_alt hv (P := (1 : Matrix N N C)) (Q := B) (by simp)
      ((intFun_eq_span N).symm.trans (heq.symm.trans hB))
    rw [hBc, Matrix.det_one, map_one] at h1
    rw [h1, one_pow] at hcN
    exact absurd hcN.symm (pow_lt_one₀ zero_le hp hpp).ne
  obtain ⟨k, hkK, hk0⟩ := hKne
  letI : Module (ZMod p) N := AddCommGroup.zmodModule hN
  have hsm : ∀ (a : ZMod p) (x : N), x ∈ K → a • x ∈ K := by
    intro a x hx
    have h1 : a • x = a.val • x := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      exact Nat.cast_smul_eq_nsmul (ZMod p) _ _
    rw [h1]
    exact K.nsmul_mem hx _
  let f : ZMod p × ZMod p →+ N :=
    { toFun := fun z => z.1 • k + z.2 • t
      map_zero' := by simp
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel }
  have hK2 : ∀ z, f z ∈ K ↔ z.2 = 0 := by
    rintro ⟨a, b⟩
    show a • k + b • t ∈ K ↔ b = 0
    constructor
    · intro h
      by_contra hb
      have h1 : b • t ∈ K := (K.add_mem_cancel_left (hsm a k hkK)).1 h
      have h2 := hsm b⁻¹ _ h1
      rw [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2
      exact htK h2
    · rintro rfl
      simpa using hsm a k hkK
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have hb : b = 0 := (hK2 (a, b)).1 (by rw [h]; exact K.zero_mem)
    subst hb
    have h1 : a • k = 0 := by simpa [f] using h
    have ha : a = 0 := by
      by_contra ha
      exact hk0 (by rw [← one_smul (ZMod p) k, ← inv_mul_cancel₀ ha, mul_smul, h1, smul_zero])
    rw [ha]
    rfl
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [ZMod.card, hcard, sq]⟩
  let e : ZMod p × ZMod p ≃+ N := AddEquiv.ofBijective f hbij
  have he : ∀ z, e z = f z := fun _ => rfl
  refine ⟨e, ?_⟩
  have hQ : AA.carrier.map (LinearMap.funLeft R C (e : ZMod p × ZMod p → N)) =
      AA.carrier.map (pbE (C := C) (R := R) e : (N → C) →ₗ[R] (ZMod p × ZMod p → C)) := rfl
  set Q := AA.carrier.map (LinearMap.funLeft R C (e : ZMod p × ZMod p → N)) with hQdef
  have hQmul : ∀ a b, a ∈ Q → b ∈ Q → a * b ∈ Q := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, AA.mul_mem a b ha hb, rfl⟩

  have hQ1 : ∀ h ∈ Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C) (x : ZMod p) => ψ x),
      (fun z : ZMod p × ZMod p => h z.1) ∈ Q := by
    intro h hh
    have hle : Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C) (x : ZMod p) => ψ x) ≤
        Q.comap (LinearMap.funLeft R C (Prod.fst : ZMod p × ZMod p → ZMod p)) := by
      rw [Submodule.span_le]
      rintro _ ⟨ψ, rfl⟩
      let χ : AddChar N C := ψ.compAddMonoidHom
        ((AddMonoidHom.fst (ZMod p) (ZMod p)).comp e.symm.toAddMonoidHom)
      refine ⟨fun x => χ x, GlobalTheory.T.hopf_order_contains_add_characters p C v R hv hp N AA χ, ?_⟩
      funext z
      simp [χ, LinearMap.funLeft_apply]
    exact hle hh

  have hQ2 : ∀ h ∈ intFun (C := C) R (ZMod p), (fun z : ZMod p × ZMod p => h z.2) ∈ Q := by
    intro h hh
    have hle : intFun (C := C) R (ZMod p) ≤
        Q.comap (LinearMap.funLeft R C (Prod.snd : ZMod p × ZMod p → ZMod p)) := by
      rw [intFun_eq_span, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      refine ⟨_, hcoset (-(f (0, b))), ?_⟩
      funext z
      have h1 : e z + -(f (0, b)) = f (z.1, z.2 - b) := by
        rw [he, ← map_neg, ← map_add]
        congr 1
        ext <;> simp [sub_eq_add_neg]
      simp only [LinearMap.funLeft_apply, h1]
      by_cases hb : z.2 = b
      · have hm : f (z.1, z.2 - b) ∈ (K : Set N) := (hK2 _).2 (sub_eq_zero.2 hb)
        rw [Set.indicator_of_mem hm, hb, Matrix.one_apply_eq]
        rfl
      · have hm : f (z.1, z.2 - b) ∉ (K : Set N) := fun hc =>
          hb (sub_eq_zero.1 ((hK2 _).1 hc))
        rw [Set.indicator_of_notMem hm, Matrix.one_apply_ne hb]
    exact hle hh
  have hle : tens (Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C) (x : ZMod p) => ψ x))
      (intFun R (ZMod p)) ≤ Q := by
    rw [tens, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hQmul _ _ (hQ1 a ha) (hQ2 b hb)
  obtain ⟨c, hc, hc2⟩ := exists_hasColen_tens (R := R) p hv hp
  have hcc : c = cN := (pow_left_inj₀ zero_le zero_le two_ne_zero).1 (hc2.trans hcN.symm)
  subst hcc
  exact (eq_of_le_of_hasColen hv hle hcN0 hc (hQ ▸ hasColen_map v e _ _ hcol)).symm
end GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
