-- Prove2me | solution 1 for GlobalTheory.FormalChartOf.exists_formalChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:46:21.03995+00:00
-- url     : https://prove2.me/submissions/6a495aeb-bf46-4cab-a0bf-3950df6944a0

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_4b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFormalChart
import Theorems.hex_d1.hex_31.Thm_GlobalTheory_FormalChartOf_tsze_nil
import Theorems.hex_cb.hex_e7.Thm_GlobalTheory_FormalChartOf_e_zero
import Theorems.hex_53.hex_03.Thm_GlobalTheory_FormalChartOf_exists_basis
import Theorems.hex_c1.hex_c9.Thm_GlobalTheory_FormalChartOf_mem_max_iff
import Theorems.hex_47.hex_cd.Thm_GlobalTheory_FormalChartOf_nil_of_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FormalChartOf
variable {R₀ : Type} [CommRing R₀]
namespace GlobalTheory.FormalChartOf
theorem _root_.solution :
  (∀ {R₀ : Type} [CommRing R₀] (G : Over (Spec (CommRingCat.of R₀))) [GrpObj G] [IsCommMonObj G] [IsLocalRing R₀] (g : ℕ), SmoothOfRelativeDimension g G.hom →
    ∃ x : ∀ (S : Type) [CommRing S] [Algebra R₀ S], (Fin g → S) → (sp (R₀ := R₀) S ⟶ G),
      (∀ (S : Type) [CommRing S] [Algebra R₀ S], x S 0 = 1) ∧
      (∀ (S : Type) [CommRing S] [Algebra R₀ S] (S' : Type) [CommRing S'] [Algebra R₀ S'] (φ : S →ₐ[R₀] S') (a : Fin g → S),
        (∀ i, IsNilpotent (a i)) → spMap φ ≫ x S a = x S' (fun i => φ (a i))) ∧
      (∀ (S : Type) [CommRing S] [Algebra R₀ S] (a b : Fin g → S), (∀ i, IsNilpotent (a i)) → (∀ i, IsNilpotent (b i)) → x S a = x S b → a = b) ∧
      (∀ (S : Type) [CommRing S] [Algebra R₀ S] (S' : Type) [CommRing S'] [Algebra R₀ S'] (ρ : S →ₐ[R₀] S'), Function.Surjective ρ →
        (∀ a ∈ RingHom.ker ρ, IsNilpotent a) → ∀ z : sp (R₀ := R₀) S ⟶ G, spMap ρ ≫ z = 1 →
        ∃ a : Fin g → S, (∀ i, a i ∈ RingHom.ker ρ) ∧ z = x S a)) →
  (∀ {R₀ : Type} [CommRing R₀] (G : Over (Spec (CommRingCat.of R₀))) [GrpObj G] [IsCommMonObj G] (g : ℕ) (x : ∀ (S : Type) [CommRing S] [Algebra R₀ S], (Fin g → S) → (sp (R₀ := R₀) S ⟶ G)),
    ((∀ (S : Type) [CommRing S] [Algebra R₀ S], x S 0 = 1) ∧
      (∀ (S : Type) [CommRing S] [Algebra R₀ S] (S' : Type) [CommRing S'] [Algebra R₀ S'] (φ : S →ₐ[R₀] S') (a : Fin g → S),
        (∀ i, IsNilpotent (a i)) → spMap φ ≫ x S a = x S' (fun i => φ (a i))) ∧
      (∀ (S : Type) [CommRing S] [Algebra R₀ S] (a b : Fin g → S), (∀ i, IsNilpotent (a i)) → (∀ i, IsNilpotent (b i)) → x S a = x S b → a = b) ∧
      (∀ (S : Type) [CommRing S] [Algebra R₀ S] (S' : Type) [CommRing S'] [Algebra R₀ S'] (ρ : S →ₐ[R₀] S'), Function.Surjective ρ →
        (∀ a ∈ RingHom.ker ρ, IsNilpotent a) → ∀ z : sp (R₀ := R₀) S ⟶ G, spMap ρ ≫ z = 1 →
        ∃ a : Fin g → S, (∀ i, a i ∈ RingHom.ker ρ) ∧ z = x S a)) →
    ∃ F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) R₀, ∀ (S : Type) [CommRing S] [Algebra R₀ S] (a b : Fin g → S), (∀ i, IsNilpotent (a i)) → (∀ i, IsNilpotent (b i)) →
      (∀ k, fAdd F a b k ∈ Ideal.span (Set.range a ∪ Set.range b)) ∧ x S a * x S b = x S (fAdd F a b)) →
  (∀ {R₀ : Type} [CommRing R₀] (G : Over (Spec (CommRingCat.of R₀))) [GrpObj G] [IsCommMonObj G] [IsLocalRing R₀] (g : ℕ) (B : BX R₀) (e : ∀ R : LAlg R₀, B.G R → (sp (R₀ := R₀) (R : Type) ⟶ G)), (∀ R, Function.Bijective (e R)) → (∀ R x y, e R (x + y) = e R x * e R y) →
    (∀ {R S : LAlg R₀} (f : LHom R S) (x : B.G R), e S (B.map f x) = spMap f.1 ≫ e R x) →
    SmoothOfRelativeDimension g G.hom → ∀ K : LAlg R₀, maximalIdeal (K : Type) = ⊥ →
    IsLocalHom (algebraMap R₀ (K : Type)) → Nonempty (FormalChartAtZero B K g)) := by
  intro hN hL R₀ _ G _ _ _ g B e he hadd hen hsm K hK hKl
  obtain ⟨x, hx⟩ := hN G g hsm
  obtain ⟨F, hF⟩ := hL G g x hx
  obtain ⟨h0, hnat, hinj, hsurj⟩ := hx
  obtain ⟨gb, hgb⟩ := exists_basis x h0 hnat hinj hsurj B e he hadd hen
  have hFn : ∀ (S : Type) [CommRing S] [Algebra R₀ S] (a b : Fin g → S), (∀ i, IsNilpotent (a i)) →
      (∀ i, IsNilpotent (b i)) → ∀ k, IsNilpotent (fAdd F a b k) :=
    fun S _ _ a b ha hb k => nil_of_mem_span ha hb ((hF S a b ha hb).1 k)
  have hχ : ∀ {R : LAlg R₀} (ρ : LHom R K), IsNilOver ρ →
      ∃ χ : {y : B.G R // B.map ρ y = 0} ≃ (Fin g → maximalIdeal (R : Type)),
        ∀ y, e R y.1 = x R (fun k => (χ y k : (R : Type))) := by
    intro R ρ hρ
    have hn : ∀ (a : Fin g → maximalIdeal (R : Type)) k, IsNilpotent (a k : (R : Type)) :=
      fun a k => hρ.2 _ ((mem_max_iff hK ρ hρ _).1 (a k).2)
    have hex : ∀ y : {y : B.G R // B.map ρ y = 0}, ∃ a : Fin g → maximalIdeal (R : Type),
        e R y.1 = x R (fun k => (a k : (R : Type))) := by
      intro y
      obtain ⟨c, hc, hxc⟩ := hsurj R K ρ.1 hρ.1 hρ.2 (e R y.1) (by
        rw [← hen, y.2, e_zero B e hadd])
      exact ⟨fun k => ⟨c k, (mem_max_iff hK ρ hρ _).2 (hc k)⟩, hxc⟩
    choose c hc using hex
    refine ⟨Equiv.ofBijective c ⟨fun y y' h => ?_, fun a => ?_⟩, hc⟩
    · exact Subtype.ext ((he R).1 (by rw [hc, hc, h]))
    · obtain ⟨y, hy⟩ := (he R).2 (x R (fun k => (a k : (R : Type))))
      have hy0 : B.map ρ y = 0 := by
        apply (he _).1
        rw [hen, hy, e_zero B e hadd, hnat _ _ ρ.1 _ (hn a), ← h0 K]
        congr 1
        funext k
        exact (mem_max_iff hK ρ hρ _).1 (a k).2
      refine ⟨⟨y, hy0⟩, funext fun k => Subtype.ext ?_⟩
      exact congrFun (hinj _ _ _ (hn _) (hn a) ((hc ⟨y, hy0⟩).symm.trans hy)) k
  choose χ hχ using @hχ
  have hn : ∀ {R : LAlg R₀} (ρ : LHom R K) (hρ : IsNilOver ρ)
      (a : Fin g → maximalIdeal (R : Type)) k, IsNilpotent (a k : (R : Type)) :=
    fun ρ hρ a k => hρ.2 _ ((mem_max_iff hK ρ hρ _).1 (a k).2)
  refine ⟨⟨F, ?_, ?_, ?_, gb, fun {R} ρ hρ => @χ R ρ hρ, ?_, ?_, ?_⟩⟩
  · intro S _ _ a ha
    have hz : ∀ i, IsNilpotent ((0 : Fin g → S) i) := fun _ => IsNilpotent.zero
    apply hinj S _ _ (hFn S a 0 ha hz) ha
    rw [← (hF S a 0 ha hz).2, h0, _root_.mul_one]
  · intro S _ _ a b ha hb
    apply hinj S _ _ (hFn S a b ha hb) (hFn S b a hb ha)
    rw [← (hF S a b ha hb).2, ← (hF S b a hb ha).2, _root_.mul_comm]
  · intro S _ _ a b c ha hb hc
    have hab := hFn S a b ha hb
    have hbc := hFn S b c hb hc
    apply hinj S _ _ (hFn S _ c hab hc) (hFn S a _ ha hbc)
    rw [← (hF S _ c hab hc).2, ← (hF S a _ ha hbc).2, ← (hF S a b ha hb).2, ← (hF S b c hb hc).2,
      _root_.mul_assoc]
  · intro R ρ hρ y z
    apply hinj R _ _ (hn ρ hρ _) (hFn R _ _ (hn ρ hρ _) (hn ρ hρ _))
    rw [← (hF R _ _ (hn ρ hρ _) (hn ρ hρ _)).2, ← hχ, ← hχ, ← hχ, hadd]
  · intro R R' ρ ρ' hρ hρ' f hf y k
    refine congrFun (hinj R' (fun k => (χ ρ' hρ' ⟨B.map f y.1, map_nat_ker B ρ ρ' f hf y⟩ k : (R' : Type)))
      (fun k => f.1 (χ ρ hρ y k : (R : Type))) (hn ρ' hρ' _) (fun k => (hn ρ hρ _ k).map f.1) ?_) k
    rw [← hχ, ← hnat _ _ f.1 _ (hn ρ hρ _), ← hχ, hen]
  · intro R S ρ hρ π hπ ρS hfac w i k
    have hi : (i : (R : Type)) * i = 0 := by
      have h : (i : (R : Type)) * i ∈ RingHom.ker π.1 ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul i.2 i.2
      rw [hπ.2] at h
      exact h
    have hR : IsLocalHom (algebraMap R₀ (R : Type)) := ⟨fun a h => hKl.map_nonunit a (by
      rw [← ρ.1.commutes]
      exact h.map ρ.1)⟩
    let f : LHom (dualL R₀) R := dualToL R hR i hi
    have hfa : ∀ a : DualNumber R₀, f.1 a = algebraMap R₀ _ a.fst + a.snd • (i : (R : Type)) :=
      fun a => dualTo_apply _ hi a
    have hf : ∀ a ∈ (dualProj R₀).ker, f.1.toLinearMap a ∈ π.ker := by
      intro a ha
      have ha' : TrivSqZeroExt.fst a = 0 := ha
      change f.1 a ∈ π.ker
      rw [hfa, ha', map_zero, zero_add]
      exact π.ker.smul_mem _ i.2
    have h := B.tg_nat _ _ dualProj_sqZero hπ f hf (w ⊗ₜ epsK R₀)
    have h2 : f.1.toLinearMap.restrict hf (epsK R₀) = i := by
      apply Subtype.ext
      change f.1 DualNumber.eps = i
      rw [hfa]
      simp
    rw [LinearMap.lTensor_tmul, h2] at h
    refine congrFun (hinj R
      (fun k => (χ ρ hρ ⟨B.tg π hπ (w ⊗ₜ i), map_tg_ker B ρ π hπ ρS hfac _⟩ k : (R : Type)))
      (fun k => gb.repr w k • (i : (R : Type))) (hn ρ hρ _)
      (fun k => IsNilpotent.smul ⟨2, by rw [pow_two, hi]⟩ _) ?_) k
    rw [← hχ]
    change e R (B.tg π hπ (w ⊗ₜ i)) = _
    rw [h, hen, hgb]
    refine (hnat _ _ f.1 _ (fun k => tsze_nil _ rfl)).trans ?_
    congr 1
    funext k
    rw [hfa]
    simp
end GlobalTheory.FormalChartOf
