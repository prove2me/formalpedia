-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.exists_upper
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:18:31.251711+00:00
-- url     : https://prove2.me/submissions/46b45462-ad6b-48e7-9f47-0ce8a7de77f2

import Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped TensorProduct

theorem aux_mul {K : Type} [Field K] [NumberField K] (e : K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : K) * e ∈ (algebraMap (𝓞 K) K).range := by
  have halg : IsAlgebraic ℤ e := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic e)
  obtain ⟨d, hd, hi⟩ := halg.exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  have h : IsIntegral ℤ ((d.natAbs : K) * e) := by
    rcases Int.natAbs_eq d with h | h
    · have : (d.natAbs : K) * e = d • e := by
        rw [zsmul_eq_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi
    · have : (d.natAbs : K) * e = -(d • e) := by
        rw [zsmul_eq_mul, ← neg_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi.neg
  exact ⟨⟨_, h⟩, rfl⟩

section
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)

theorem aux_intF (f : F) (h : f ∈ (algebraMap (𝓞 F) F).range) : IntF f := by
  obtain ⟨r, rfl⟩ := h
  intro v
  show algebraMap (𝓞 F) (v.adicCompletion F) r ∈ v.adicCompletionIntegers F
  exact HeightOneSpectrum.coe_mem_adicCompletionIntegers v r

theorem aux_clear (s : Finset F) : ∃ D : ℕ, 0 < D ∧ ∀ f ∈ s, ((D : F) * f) ∈ (algebraMap (𝓞 F) F).range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨D, hD, h⟩ := ih
    obtain ⟨m, hm, ha⟩ := aux_mul a
    refine ⟨m * D, Nat.mul_pos hm hD, fun f hf => ?_⟩
    rw [Nat.cast_mul]
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [mul_comm (m:F), mul_assoc]
      exact mul_mem (natCast_mem _ D) ha
    · rw [mul_assoc]
      exact mul_mem (natCast_mem _ m) (h f hf)

theorem aux_lat {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG) :
    ∃ D : ℕ, 0 < D ∧ ∀ l ∈ L, ∀ j k, ((D : F) * b.repr (l j) k) ∈ (algebraMap (𝓞 F) F).range := by
  classical
  haveI : Module.Finite (𝓞 E) L := Module.Finite.iff_fg.mpr hfg
  have hZ : Module.Finite ℤ L := Module.Finite.trans (𝓞 E) L
  obtain ⟨s, hs⟩ := hZ.fg_top
  set T : Finset F := s.biUnion fun g => (Finset.univ : Finset (Fin n × ι)).image
    fun p => b.repr ((g : Fin n → E) p.1) p.2 with hT
  obtain ⟨D, hD, h⟩ := aux_clear T
  refine ⟨D, hD, fun l hl j k => ?_⟩
  have key : ∀ x : L, x ∈ Submodule.span ℤ (s : Set L) → ∀ j k,
      ((D : F) * b.repr ((x : Fin n → E) j) k) ∈ (algebraMap (𝓞 F) F).range := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      intro j k
      refine h _ ?_
      rw [hT]
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩⟩
    | zero =>
      intro j k
      have : (((0 : L) : Fin n → E) j) = 0 := rfl
      rw [this, map_zero, Finsupp.zero_apply, mul_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      intro j k
      have : (((x + y : L) : Fin n → E) j) = (x : Fin n → E) j + (y : Fin n → E) j := rfl
      rw [this, map_add, Finsupp.add_apply, mul_add]
      exact add_mem (hx j k) (hy j k)
    | smul c x _ hx =>
      intro j k
      have : (((c • x : L) : Fin n → E) j) = c • (x : Fin n → E) j := by
        rw [Submodule.coe_smul_of_tower, Pi.smul_apply]
      rw [this, map_zsmul, Finsupp.smul_apply, mul_smul_comm]
      exact zsmul_mem (hx j k) c
  exact key ⟨l, hl⟩ (by rw [hs]; trivial) j k

theorem aux_coord_tmul (e : E) (a : FiniteAdeleRing (𝓞 F) F) (k : ι) :
    coord b (e ⊗ₜ[F] a) k = b.repr e k • a := rfl

theorem aux_expand (x : E ⊗[F] FiniteAdeleRing (𝓞 F) F) : x = ∑ k, b k ⊗ₜ[F] coord b x k := by
  induction x using TensorProduct.induction_on with
  | zero =>
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_zero]; exact TensorProduct.tmul_zero _ _
  | tmul e a =>
    simp only [aux_coord_tmul, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, Pi.add_apply, TensorProduct.tmul_add]

theorem aux_alg (f : F) (a : FiniteAdeleRing (𝓞 F) F) (D : ℕ) :
    D • (f • a) = algebraMap F (FiniteAdeleRing (𝓞 F) F) ((D : F) * f) * a := by
  rw [nsmul_eq_mul, Algebra.smul_def, map_mul, map_natCast, mul_assoc]

theorem aux_oh (a c : FiniteAdeleRing (𝓞 F) F) (ha : a ∈ Ohat F) (hc : c ∈ Ohat F) : a * c ∈ Ohat F :=
  fun v => mul_mem (ha v) (hc v)
theorem aux_ohadd (a c : FiniteAdeleRing (𝓞 F) F) (ha : a ∈ Ohat F) (hc : c ∈ Ohat F) : a + c ∈ Ohat F :=
  fun v => add_mem (ha v) (hc v)
theorem aux_oh0 : (0 : FiniteAdeleRing (𝓞 F) F) ∈ Ohat F := fun v => zero_mem (v.adicCompletionIntegers F)
theorem aux_ohsum {α : Type} (s : Finset α) (f : α → FiniteAdeleRing (𝓞 F) F) (h : ∀ i ∈ s, f i ∈ Ohat F) :
    ∑ i ∈ s, f i ∈ Ohat F :=
  Finset.sum_induction f (fun x => x ∈ Ohat F) aux_ohadd aux_oh0 h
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
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Formalism.MainNotions.S
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "Af" => FiniteAdeleRing (𝓞 F) F
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem _root_.solution (b : Module.Basis ι F E) (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG) :
    ∃ D : ℕ, 0 < D ∧ ∀ y ∈ lamAf (F := F) L, ∀ j, IntC b (D • y j)  := by
  classical
  obtain ⟨D, hD, h⟩ := aux_lat b L hfg
  refine ⟨D, hD, fun y hy => ?_⟩
  set M : AddSubmonoid (E ⊗[F] FiniteAdeleRing (𝓞 F) F) := AddSubmonoid.closure
    {z | ∃ a : 𝓞 E, ∃ r : FiniteAdeleRing (𝓞 F) F, r ∈ Ohat F ∧ z = (a : E) ⊗ₜ[F] r} with hM
  have gen : ∀ (a : 𝓞 E) (r : FiniteAdeleRing (𝓞 F) F), r ∈ Ohat F → (a : E) ⊗ₜ[F] r ∈ M :=
    fun a r hr => AddSubmonoid.subset_closure ⟨a, r, hr, rfl⟩
  have one1 : (1 : FiniteAdeleRing (𝓞 F) F) ∈ Ohat F := fun v => one_mem (v.adicCompletionIntegers F)
  have neg1 : (-1 : FiniteAdeleRing (𝓞 F) F) ∈ Ohat F := fun v => neg_mem (one_mem (v.adicCompletionIntegers F))
  have mulM : ∀ u ∈ M, ∀ w ∈ M, u * w ∈ M := by
    intro u hu w hw
    induction hu using AddSubmonoid.closure_induction with
    | mem u hu =>
      obtain ⟨a, r, hr, rfl⟩ := hu
      induction hw using AddSubmonoid.closure_induction with
      | mem w hw =>
        obtain ⟨a', r', hr', rfl⟩ := hw
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact gen (a * a') (r * r') (aux_oh _ _ hr hr')
      | zero => rw [mul_zero]; exact zero_mem _
      | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
    | zero => rw [zero_mul]; exact zero_mem _
    | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
  have sub : ∀ c : E ⊗[F] FiniteAdeleRing (𝓞 F) F, c ∈ Formalism.MainNotions.S.IntAf F E → c ∈ M := by
    intro c hc
    unfold Formalism.MainNotions.S.IntAf Formalism.UG.tensInt at hc
    induction hc using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨⟨a, ha⟩, rfl⟩ | ⟨⟨r, hr⟩, rfl⟩
      · obtain ⟨a', ha'⟩ := ha
        show a ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F) ∈ M
        rw [← ha']
        exact gen a' 1 one1
      · show (1 : E) ⊗ₜ[F] r ∈ M
        exact gen 1 r hr
    | zero => exact zero_mem _
    | one => exact gen 1 1 one1
    | add p q _ _ hp hq => exact add_mem hp hq
    | neg p _ hp =>
      have : -p = ((1 : E) ⊗ₜ[F] (-1 : FiniteAdeleRing (𝓞 F) F)) * p := by
        rw [TensorProduct.tmul_neg, neg_mul]
        congr 1
        exact (one_mul p).symm
      rw [this]
      exact mulM _ (gen 1 (-1) neg1) _ hp
    | mul p q _ _ hp hq => exact mulM _ hp _ hq
  have main : ∀ c : E ⊗[F] FiniteAdeleRing (𝓞 F) F, c ∈ Formalism.MainNotions.S.IntAf F E →
      ∀ j, IntC b (D • (c * y j)) := by
    unfold Formalism.MainNotions.S.lamAf at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨l, hl⟩, rfl⟩ := hz
      intro c hc j k
      have cm := sub c hc
      clear hc
      show coord b (D • (c * (l j ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)))) k ∈ Ohat F
      induction cm using AddSubmonoid.closure_induction with
      | mem u hu =>
        obtain ⟨a, r, hr, rfl⟩ := hu
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_nsmul, Pi.smul_apply, aux_coord_tmul, aux_alg]
        refine aux_oh _ _ (aux_intF _ ?_) hr
        have : (a : E) * l j = (a • l) j := rfl
        rw [this]
        exact h _ (L.smul_mem a hl) j k
      | zero => rw [zero_mul, smul_zero, map_zero]; exact aux_oh0
      | add p q _ _ hp hq =>
        rw [add_mul, smul_add, map_add, Pi.add_apply]
        exact aux_ohadd _ _ hp hq
    | zero =>
      intro c _ j k
      rw [Pi.zero_apply, mul_zero, smul_zero, map_zero]; exact aux_oh0
    | add p q _ _ hp hq =>
      intro c hc j k
      rw [Pi.add_apply, mul_add, smul_add, map_add, Pi.add_apply]
      exact aux_ohadd _ _ (hp c hc j k) (hq c hc j k)
    | smul s p _ hp =>
      intro c hc j
      have : c * (s • p) j = (c * (s : E ⊗[F] FiniteAdeleRing (𝓞 F) F)) * p j := by
        rw [mul_assoc]; rfl
      rw [this]
      exact hp _ (mul_mem hc s.2) j
  intro j
  have := main 1 (one_mem _) j
  rwa [one_mul] at this

