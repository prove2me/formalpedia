-- Prove2me | solution 1 for LevelTowerAlt.isotropic_quotient_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:36.334233+00:00
-- url     : https://prove2.me/submissions/168a4f3a-c8d3-44a4-83af-e4f7fa5aae8f

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_3f.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestRest
import Definitions.hex_d2.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsotropicQuotientLattice
import Theorems.hex_9e.hex_4b.Thm_LevelTowerAlt_exists_compl
import Theorems.hex_4a.hex_f2.Thm_LevelTowerAlt_imB_span
import Theorems.hex_16.hex_b5.Thm_LevelTowerAlt_imB_iso
import Theorems.hex_aa.hex_40.Thm_LevelTowerAlt_im_part_zero
import Theorems.hex_32.hex_6c.Thm_LevelTowerAlt_span_split
import Theorems.hex_de.hex_63.Thm_LevelTowerAlt_complex_indep
import Theorems.hex_9f.hex_79.Thm_LevelTowerAlt_dot_pull
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_df.hex_36.Thm_LevelTowerAlt_eq_zero_of_re
import Theorems.hex_b3.hex_9b.Thm_LevelTowerAlt_exists_quot
import Theorems.hex_6a.hex_66.Thm_LevelTowerAlt_imB_P
import Theorems.hex_df.hex_9f.Thm_LevelTowerAlt_imB_apply
import Theorems.hex_b2.hex_23.Thm_LevelTowerAlt_ip_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (R : RiemLat E g Λ) (I : Submodule (𝓞 E) Λ), IsSaturated I → IsIsoSub R.form I → ∃ (g' : ℕ) (Λ' : Type) (_ : AddCommGroup Λ') (_ : Module (𝓞 E) Λ') (R' : RiemLat E g' Λ') (q : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), Function.Surjective q ∧ LinearMap.ker q = Submodule.span ℂ (R.P '' I) ∧ (∀ a x, q (R.B a x) = R'.B a (q x)) ∧ Set.range R'.P = q '' (R.P '' {x | ∀ y ∈ I, R.form x y = 0}) ∧ ∀ x y, (∀ v ∈ I, R.ip (R.P v) x = 0) → R'.ip (q x) (q y) = R.ip x y := by
  intro E _ _ _ g Λ _ _ Ψ _ R I hsat hI
  have := R.free
  have := R.fin
  obtain ⟨Λ', _, _, k, i, s, hli, hi, hsp, hfree, hfin, hrk, hs1, hs2, hs3, hbij⟩ :=
    exists_quot R.unimod R.alt hsat hI fun a => ⟨_, R.adj a _ (IsCMField.coe_ringOfIntegersComplexConj E a)⟩
  obtain ⟨g', q, j, hqj, hker, horth, hg⟩ := exists_compl R (Submodule.span ℂ (R.P '' I))
  have hW : Submodule.span ℂ (R.P '' I) = Submodule.span ℂ (Set.range fun b => R.P (i b)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := hsp x hx
      rw [map_sum]
      refine Submodule.sum_mem _ fun b _ => ?_
      rw [map_zsmul]
      have h : R.P (i b) ∈ Submodule.span ℂ (Set.range fun b => R.P (i b)) := Submodule.subset_span ⟨b, rfl⟩
      exact zsmul_mem h _
    · rintro _ ⟨b, rfl⟩
      exact ⟨i b, hi b, rfl⟩
  have hk : Module.finrank ℂ (Submodule.span ℂ (R.P '' I)) = k := by
    rw [hW, finrank_span_eq_card (complex_indep R hI hi hli), Fintype.card_fin]
  have hmem : ∀ x, x ∈ Submodule.span ℂ (R.P '' I) ↔ q x = 0 := fun x => by rw [← hker, LinearMap.mem_ker]
  have hsub : ∀ x, x - j (q x) ∈ Submodule.span ℂ (R.P '' I) := fun x => by
    rw [hmem, map_sub, hqj, sub_self]
  have hstab : ∀ a, Submodule.span ℂ (R.P '' I) ≤ (Submodule.span ℂ (R.P '' I)).comap (R.B a) := fun a =>
    Submodule.span_le.2 (by
      rintro _ ⟨v, hv, rfl⟩
      exact Submodule.subset_span ⟨a • v, I.smul_mem a hv, R.act a v⟩)
  have hcomm : ∀ a x, q (R.B a (j (q x))) = q (R.B a x) := fun a x => by
    have h := (hmem _).1 (hstab a (hsub x))
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h.symm
  have hq : ∀ x x', x - x' ∈ I → q (R.P x) = q (R.P x') := fun x x' h => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hmem]
    exact Submodule.subset_span ⟨_, h, rfl⟩
  have hSW : ∀ u ∈ Submodule.span ℝ (R.P '' I), u ∈ Submodule.span ℂ (R.P '' I) := fun u hu =>
    Submodule.span_le_restrictScalars ℝ ℂ _ hu
  have hS : ∀ x, (∀ y ∈ I, R.form x y = 0) → R.P x - j (q (R.P x)) ∈ Submodule.span ℝ (R.P '' I) := fun x hx => by
    obtain ⟨u, hu, u', hu', h⟩ := span_split (hsub (R.P x))
    have h1 : u' = 0 := im_part_zero R hI hu hu' (by
      rw [← h, map_sub, imB_span R (fun v hv => by rw [imB_P, hx v hv, Int.cast_zero]) hu', imB_apply,
        horth _ (hSW _ hu'), Complex.zero_im, sub_zero])
    rw [h, h1, smul_zero, add_zero]
    exact hu
  have horth' : ∀ w ∈ Submodule.span ℂ (R.P '' I), ∀ z, R.ip (j z) w = 0 := fun w hw z => by
    rw [← ip_conj, horth w hw, map_zero]
  have him : ∀ x y, (∀ v ∈ I, R.form x v = 0) → (∀ v ∈ I, R.form y v = 0) →
      imB R (j (q (R.P y))) (j (q (R.P x))) = R.form x y := fun x y hx hy => by
    have h1 := imB_iso R hI (hS y hy) (hS x hx)
    have h2 : imB R (R.P y - j (q (R.P y))) (j (q (R.P x))) = 0 := by
      rw [imB_apply, horth _ (hsub _), Complex.zero_im]
    have h3 : imB R (j (q (R.P y))) (R.P x - j (q (R.P x))) = 0 := by
      rw [imB_apply, horth' _ (hsub _), Complex.zero_im]
    rw [← imB_P]
    simp only [map_sub, LinearMap.sub_apply] at h1 h2 h3
    linarith
  have hfr : ∀ x y y', (∀ v ∈ I, R.form x v = 0) → y - y' ∈ I → R.form x y = R.form x y' := fun x y y' hx h => by
    rw [← sub_eq_zero, ← map_sub, hx _ h]
  have skew : ∀ x y, R.form x y = -R.form y x := fun x y => (LinearMap.IsAlt.neg R.alt y x).symm
  let B' : 𝓞 E →+* Module.End ℂ (Fin g' → ℂ) :=
    { toFun := fun a => q ∘ₗ R.B a ∘ₗ j
      map_one' := LinearMap.ext fun z => by
        show q (R.B 1 (j z)) = z
        rw [map_one, Module.End.one_apply, hqj]
      map_mul' := fun a b => LinearMap.ext fun z => by
        show q (R.B (a * b) (j z)) = q (R.B a (j (q (R.B b (j z)))))
        rw [hcomm, map_mul, Module.End.mul_apply]
      map_zero' := LinearMap.ext fun z => by
        show q (R.B 0 (j z)) = 0
        rw [map_zero, LinearMap.zero_apply, map_zero]
      map_add' := fun a b => LinearMap.ext fun z => by
        show q (R.B (a + b) (j z)) = q (R.B a (j z)) + q (R.B b (j z))
        rw [map_add, LinearMap.add_apply, map_add] }
  let R' : RiemLat E g' Λ' :=
    { free := hfree
      fin := hfin
      rank := by
        have h := R.rank
        omega
      form := R.form.compl₁₂ s s
      alt := fun z => R.alt (s z)
      unimod := hbij
      adj := fun a a' h x y => by
        show R.form (s (a • x)) (s y) = R.form (s x) (s (a' • y))
        rw [hfr _ _ _ (hs1 x) (hs3 a' y), ← R.adj a a' h, skew, hfr _ _ _ (hs1 y) (hs3 a x), ← skew]
      P := q.toAddMonoidHom.comp (R.P.comp s.toAddMonoidHom)
      Hm := Matrix.of fun a b => R.ip (j fun c => if b = c then 1 else 0) (j fun c => if a = c then 1 else 0)
      herm := by
        ext a b
        exact ip_conj R _ _
      pos := fun z hz => by
        rw [dot_pull]
        exact R.pos (j z) fun h => hz (by rw [← hqj z, h, map_zero])
      im := fun x y => by
        rw [dot_pull]
        exact him _ _ (hs1 x) (hs1 y)
      B := B'
      act := fun a z => by
        show q (R.P (s (a • z))) = q (R.B a (j (q (R.P (s z)))))
        rw [hcomm, ← R.act, hq _ _ (hs3 a z)] }
  refine ⟨g', Λ', inferInstance, inferInstance, R', q, fun z => ⟨j z, hqj z⟩, hker, fun a x => (hcomm a x).symm, ?_,
    fun x y hx => ?_⟩
  · ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨s z, hs1 z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨z, hz⟩ := hs2 x hx
      exact ⟨z, hq _ _ hz⟩
  · have h1 : ∀ w ∈ Submodule.span ℂ (R.P '' I), R.ip x w = 0 := fun w hw => by
      have h : Submodule.span ℂ (R.P '' I) ≤ LinearMap.ker (ipR R x) := Submodule.span_le.2 (by
        rintro _ ⟨v, hv, rfl⟩
        show R.ip x (R.P v) = 0
        rw [← ip_conj, hx v hv, map_zero])
      exact h hw
    have h2 : x - j (q x) = 0 := by
      apply eq_zero_of_re R
      have h : R.ip (x - j (q x)) (x - j (q x)) = R.ip (x - j (q x)) x - R.ip (x - j (q x)) (j (q x)) :=
        map_sub (ipR R _) _ _
      rw [h, horth _ (hsub x), ← ip_conj R x, h1 _ (hsub x), map_zero, sub_zero, Complex.zero_re]
    refine (dot_pull R j (q y) (q x)).trans ?_
    have h3 : R.ip x y - R.ip x (j (q y)) = 0 := (map_sub (ipR R x) _ _).symm.trans (h1 _ (hsub y))
    rw [← sub_eq_zero.1 h2, sub_eq_zero.1 h3]
end LevelTowerAlt
