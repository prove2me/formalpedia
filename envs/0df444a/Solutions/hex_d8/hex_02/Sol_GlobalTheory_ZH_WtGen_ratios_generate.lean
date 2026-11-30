-- Prove2me | solution 1 for GlobalTheory.ZH.WtGen.ratios_generate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:28:09.115549+00:00
-- url     : https://prove2.me/submissions/d9944b72-9f44-42c8-9c14-338dc00d2a97

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_57.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupAlgebraSingleOneMemOfSpan
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_2e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureSectionRatiosGenerateFunctions
import Theorems.hex_2d.hex_c4.Thm_GlobalTheory_ZH_WtGen_subring_eq_top
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_ZH_WtGen_span_eq_top
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WtGen
open GlobalTheory.ZH.WtPart
variable {k : Type} [Field k] (Φ : FibPre k)
namespace GlobalTheory.ZH.WtGen
theorem _root_.solution : (∀ (k : Type) [Field k] [IsAlgClosed k] (Φ : FibPre k) (I : Type) (e : Module.Basis I ℤ Φ.E.X) (φ₀ : (Φ.H 1).Sec) (V : Φ.E.B.left.Opens), IsAffineOpen V → Φ.Pure 0 φ₀ → Φ.D.q.left ⁻¹ᵁ V ≤ Out.nonzeroLocus φ₀ → (∀ (α : Φ.E.X) (x : Φ.Pt), ∃ φ : (Φ.H 1).Sec, Φ.Pure α φ ∧ ⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus φ) → ∀ R : Subring Γ(Φ.G.left, Φ.D.q.left ⁻¹ᵁ V), (∀ a, (Φ.D.q.left.app V).hom a ∈ R) → (∀ i (φ : (Φ.H 1).Sec) r, (Φ.Pure (e i) φ ∨ Φ.Pure (-e i) φ) → IsRatio φ φ₀ _ r → r ∈ R) → R = ⊤) := by
  intro k _ _ Φ I e φ₀ V hV hφ₀ hVφ hx R h0 hR
  rw [eq_top_iff]
  intro s _
  let J : Ideal Γ(Φ.E.B.left, V) :=
    { carrier := {a | (Φ.D.q.left.app V).hom a * s ∈ R}
      zero_mem' := by
        show _ ∈ R
        rw [map_zero, zero_mul]; exact R.zero_mem
      add_mem' := fun {a b} ha hb => by
        show _ ∈ R
        rw [map_add, add_mul]; exact R.add_mem ha hb
      smul_mem' := fun c a ha => by
        show _ ∈ R
        rw [smul_eq_mul, map_mul, _root_.mul_assoc]; exact R.mul_mem (h0 c) ha }
  suffices hJ : J = ⊤ by
    have h1 : (Φ.D.q.left.app V).hom 1 * s ∈ R := (hJ.ge (Submodule.mem_top : (1 : Γ(Φ.E.B.left, V)) ∈ ⊤) :)
    rwa [map_one, _root_.one_mul] at h1
  rw [← Ideal.span_eq J, ← hV.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun a => Φ.E.B.left.basicOpen_le _) fun b hb => ?_
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 (Φ.isLB.cover.ge (show b ∈ ⊤ from trivial))
  obtain ⟨f, hfl, hbf⟩ := hV.exists_basicOpen_le ⟨b, hl⟩ hb
  have hW := hV.basicOpen f
  have hWV := Φ.E.B.left.basicOpen_le f
  let σ := resG _ (Φ.D.q.left.preimage_mono hWV)
  let F := (Φ.D.q.left.app V).hom f
  have hS : satur σ F R (h0 f) = ⊤ := by
    refine subring_eq_top (Φ.D.coord (Φ.ch l) _ hW (hfl.trans (Φ.le l))) e _ (fun a => ?_) fun i =>
      ⟨span_eq_top Φ hφ₀ hVφ hW hWV l hfl (hx _) _ fun φ r hφ hr =>
        ⟨0, r, hR i φ r (Or.inl hφ) hr, by rw [pow_zero, _root_.one_mul]⟩,
      span_eq_top Φ hφ₀ hVφ hW hWV l hfl (hx _) _ fun φ r hφ hr =>
        ⟨0, r, hR i φ r (Or.inr hφ) hr, by rw [pow_zero, _root_.one_mul]⟩⟩
    have := hV.isLocalization_basicOpen f
    obtain ⟨⟨a', _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f) a
    refine ⟨n, _, h0 a', ?_⟩
    have ha' : a * resG _ hWV (f ^ n) = resG _ hWV a' := ha
    change resG _ _ _ ^ n * _ = resG _ _ _
    rw [rapp _ hWV, rapp _ hWV, ← ha', map_mul, map_pow, map_pow, mul_comm]
  obtain ⟨n, r, hr, hnr⟩ : σ s ∈ satur σ F R (h0 f) := hS.ge (Subring.mem_top _)
  have := Φ.D.q_affine
  have hz : resG _ (Φ.G.left.basicOpen_le F) (F ^ n * s - r) = 0 := by
    have hle : Φ.G.left.basicOpen F ≤ Φ.D.q.left ⁻¹ᵁ Φ.E.B.left.basicOpen f :=
      (Scheme.preimage_basicOpen _ _).ge
    have : σ (F ^ n * s - r) = 0 := by rw [map_sub, map_mul, map_pow, hnr, sub_self]
    rw [← rr (Φ.D.q.left.preimage_mono hWV) hle]
    exact (congrArg (resG _ hle) this).trans (map_zero _)
  obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen Φ.G.left
    (hV.preimage Φ.D.q.left) (F ^ n * s - r) F hz
  have hmem : f ^ (m + n + 1) ∈ J := by
    show _ ∈ R
    have : F ^ (m + n + 1) * s = F ^ (m + 1) * r := by linear_combination F * hm
    rw [map_pow, this]
    exact R.mul_mem (R.pow_mem (h0 f) _) hr
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨_, hmem⟩, ?_⟩
  rw [Scheme.basicOpen_pow _ _ (Nat.succ_pos _)]
  exact hbf
end GlobalTheory.ZH.WtGen
