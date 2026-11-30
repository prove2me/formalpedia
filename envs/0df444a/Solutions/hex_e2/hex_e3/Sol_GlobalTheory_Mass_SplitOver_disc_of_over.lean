-- Prove2me | solution 1 for GlobalTheory.Mass.SplitOver.disc_of_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:10:33.557526+00:00
-- url     : https://prove2.me/submissions/6c38310b-c388-4e91-90ea-f721a60249ef

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Theorems.hex_59.hex_c1.Thm_GlobalTheory_Mass_SplitOver_cyc_iff
import Theorems.hex_4e.hex_56.Thm_GlobalTheory_Mass_SplitOver_cj_cj
import Theorems.hex_1e.hex_c1.Thm_GlobalTheory_Mass_SplitOver_mem_conj
import Theorems.hex_98.hex_1a.Thm_GlobalTheory_Mass_SplitOver_adj
import Theorems.hex_66.hex_1c.Thm_GlobalTheory_Mass_SplitOver_smul_mem_of_gen
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_96.hex_da.Thm_Formalism_HermitianLatticesTheory_genusBasic_hsmul_left
import Theorems.hex_ed.hex_9e.Thm_Formalism_HermitianLatticesTheory_genusBasic_mem_one_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.SplitOver
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (hn : h.Nondegenerate)
include hs hn
namespace GlobalTheory.Mass.SplitOver
theorem _root_.solution (P : Ideal (𝓞 K)) (hP0 : P ≠ ⊥) (hc : IsCoprime P (conjIdeal (K := K) P))
    (M L : Submodule (𝓞 K) V) (hM : Submodule.IsLattice K M) (hMu : IsUnimodular h M) (hLM : L ≤ M)
    (e : Nonempty ((↥M ⧸ L.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ P))) :
    IsIntLat h L ∧
      Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ P * conjIdeal (K := K) P)) := by
  have dl := dualLattice (𝓞 K) K V h hs hn star_algebraMap_ringOfIntegers_mem_range
  obtain ⟨an, -, -, hint, huni⟩ := dualBasic (𝓞 K) K V h hs star_algebraMap_ringOfIntegers_mem_range
  obtain ⟨p, hp, q, hq, hpq⟩ := Ideal.isCoprime_iff_exists.1 hc
  obtain ⟨m, hm, k1, k2⟩ := (cyc_iff _ _ _).1 e
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hMu' : dual h M = M := hMu
  have hP : ∀ a ∈ P, ∀ y ∈ M, a • y ∈ L := fun a ha y hy => smul_mem_of_gen k1 k2 ha hy
  have hL : Submodule.IsLattice K L := by
    refine ⟨hM.fg.of_le hLM, ?_⟩
    rw [eq_top_iff, ← hM.span_eq_top, Submodule.span_le]
    intro y hy
    have hne : algebraMap (𝓞 K) K t ≠ 0 := (map_ne_zero_iff _ genusCovol_hinj).2 ht0
    have : y = (algebraMap (𝓞 K) K t)⁻¹ • (t • y) := by
      rw [← algebraMap_smul K t y, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hP t ht y hy))
  have hMD : M ≤ dual h L := hMu' ▸ an _ _ hLM
  have hDD := (dl L hL).2.1
  refine ⟨⟨hL, (hint L).2 (hLM.trans hMD)⟩, ?_⟩
  have test : ∀ d ∈ dual h L, h m d ∈ (1 : Submodule (𝓞 K) K) → d ∈ M := by
    intro d hd hmd
    rw [← hMu', dualBasic_mem_dual]
    intro y hy
    obtain ⟨r, hr⟩ := k1 y hy
    have : h y d = h (y - r • m) d + h (r • m) d := by simp
    rw [this]
    refine Submodule.add_mem _ ((dualBasic_mem_dual h L d).1 hd _ hr) ?_
    rw [genusBasic_hsmul_left genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range]
    exact genusBasic_mem_one_mul _ hmd _
  have hQ : ∀ b ∈ conjIdeal (K := K) P, ∀ d ∈ dual h L, b • d ∈ M := by
    intro b hb d hd
    refine test _ (Submodule.smul_mem _ b hd) ?_
    rw [adj]
    exact (dualBasic_mem_dual h L d).1 hd _ ((k2 _).2 ((mem_conj P b).1 hb))
  have hQ' : ∀ b, (∀ d ∈ dual h L, b • d ∈ M) → b ∈ conjIdeal (K := K) P := by
    intro b hb
    rw [mem_conj, ← k2, ← hDD, dualBasic_mem_dual]
    intro d hd
    rw [adj, cj_cj]
    exact (dualBasic_mem_dual h M m).1 (hMu'.symm ▸ hm) _ (hb d hd)

  obtain ⟨d₀, hd₀, gen⟩ : ∃ d₀ ∈ dual h L, ∀ d ∈ dual h L, ∃ v : 𝓞 K, d - v • d₀ ∈ M := by
    have hs0 : cj t ≠ 0 := fun e => ht0 (by rw [← cj_cj t, e, map_zero])
    have hne : algebraMap (𝓞 K) K (cj t) ≠ 0 := (map_ne_zero_iff _ genusCovol_hinj).2 hs0
    let φ : V →ₗ[𝓞 K] K := (h (t • m)).restrictScalars (𝓞 K)
    have hφ : ∀ d, φ d = algebraMap (𝓞 K) K (cj t) * h m d := fun d =>
      genusBasic_hsmul_left genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range h t m d
    let J : Ideal (𝓞 K) := ((dual h L).map φ).comap (Algebra.linearMap (𝓞 K) K)
    obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq (I := Ideal.span {cj t})
      (J := Ideal.span {cj t} ⊔ J) le_sup_left (by simpa using hs0)
    have ha1 : a ∈ Ideal.span {cj t} ⊔ J := ha ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
    obtain ⟨b, hb, c₀, hc₀, rfl⟩ := Submodule.mem_sup.1 ha1
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    obtain ⟨d₀, hd₀, e₀⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hc₀)
    refine ⟨d₀, hd₀, fun d hd => ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_one.1 ((dualBasic_mem_dual h L d).1 hd _ (hP t ht m hm))
    have hcJ : c ∈ Ideal.span {cj t} ⊔ J :=
      Ideal.mem_sup_right (Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨d, hd, hc.symm⟩))
    rw [← ha] at hcJ
    obtain ⟨b, hb, b', hb', e1⟩ := Submodule.mem_sup.1 hcJ
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.1 hb'
    refine ⟨v, test _ (Submodule.sub_mem _ hd (Submodule.smul_mem _ v hd₀))
      (Submodule.mem_one.2 ⟨x + v * u, mul_left_cancel₀ hne ?_⟩)⟩
    have e2 : φ d = algebraMap (𝓞 K) K c := hc.symm
    have e3 : φ d₀ = algebraMap (𝓞 K) K c₀ := e₀
    rw [← hφ, map_sub, map_smul, e2, e3, ← e1, Algebra.smul_def]
    simp only [map_add, map_mul]
    ring
  have gen' : ∀ r, r • d₀ ∈ M ↔ r ∈ conjIdeal (K := K) P := by
    refine fun r => ⟨fun hr => hQ' r fun d hd => ?_, fun hr => hQ r hr d₀ hd₀⟩
    obtain ⟨v, hv⟩ := gen d hd
    have : r • d = r • (d - v • d₀) + v • r • d₀ := by rw [smul_sub, smul_comm r v, sub_add_cancel]
    rw [this]
    exact M.add_mem (M.smul_mem r hv) (M.smul_mem v hr)
  have hq' : q = 1 - p := by rw [← hpq]; ring
  refine (cyc_iff _ _ _).2 ⟨q • m + p • d₀,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (hMD hm)) (Submodule.smul_mem _ _ hd₀), fun d hd => ?_,
    fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨v, hv⟩ := gen d hd
    obtain ⟨u, hu⟩ := k1 _ (M.add_mem hv (M.smul_mem v (hQ q hq d₀ hd₀)))
    refine ⟨v * p + u * q, ?_⟩
    have : d - (v * p + u * q) • (q • m + p • d₀) = (d - v • d₀ + v • q • d₀ - u • m)
        + p • ((u * (2 - p) - v * q) • m) + p • ((v - u) • q • d₀) := by
      rw [hq']; module
    rw [this]
    exact L.add_mem (L.add_mem hu (hP p hp _ (M.smul_mem _ hm)))
      (hP p hp _ (M.smul_mem _ (hQ q hq d₀ hd₀)))
  · have e1 : r = r * p + r * q := by rw [← mul_add, hpq, mul_one]
    have h1 : r ∈ conjIdeal (K := K) P := by
      have : (r * p) • d₀ = r • (q • m + p • d₀) - (r * q) • m := by module
      have h2 : (r * p) • d₀ ∈ M := this ▸ M.sub_mem (hLM hr) (M.smul_mem _ hm)
      rw [e1]
      exact Ideal.add_mem _ ((gen' _).1 h2) (Ideal.mul_mem_left _ r hq)
    have h2 : r ∈ P := by
      have : (r * q) • m = r • (q • m + p • d₀) - p • r • d₀ := by module
      have h3 : (r * q) • m ∈ L := this ▸ L.sub_mem hr (hP p hp _ (hQ r h1 d₀ hd₀))
      rw [e1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ r hp) ((k2 _).1 h3)
    rw [e1]
    exact Ideal.add_mem _ (mul_comm r p ▸ Ideal.mul_mem_mul hp h1) (Ideal.mul_mem_mul h2 hq)
  · have : r • (q • m + p • d₀) = r • q • m + p • r • d₀ := by module
    rw [this]
    exact L.add_mem (hP r (Ideal.mul_le_left hr) _ (M.smul_mem q hm))
      (hP p hp _ (hQ r (Ideal.mul_le_right hr) d₀ hd₀))
end GlobalTheory.Mass.SplitOver
