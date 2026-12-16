-- Prove2me | solution 1 for P2M_GlobalTheory_T_natCard_torsion_quot_span_dvd_of_range_subset__7f3985e9875f
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:38:53.73302+00:00
-- url     : https://prove2.me/submissions/1763283a-ae60-43ad-bf14-d131a32d7f0d

import Mathlib
import Definitions.hex_2b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardTorsionQuotSpanDvdOfRangeSubset
import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_db.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardTorsionQuotSpanDvdOfRangeSubsetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [AddCommGroup L] {m n : ℕ} (δ : Fin m → L) (γ : Fin n → L), LinearIndependent ℤ δ →
    Set.range γ ⊆ Set.range δ →
    Nat.card (Submodule.torsion ℤ (L ⧸ Submodule.span ℤ (Set.range γ))) ∣
      Nat.card (Submodule.torsion ℤ (L ⧸ Submodule.span ℤ (Set.range δ))) := by
  intro L _ m n δ γ hδ hγ
  have hGD : Submodule.span ℤ (Set.range γ) ≤ Submodule.span ℤ (Set.range δ) := Submodule.span_mono hγ
  choose σ hσ using fun j => hγ ⟨j, rfl⟩
  have key : ∀ x ∈ Submodule.span ℤ (Set.range δ), ∀ k : ℤ, k ≠ 0 →
      k • x ∈ Submodule.span ℤ (Set.range γ) → x ∈ Submodule.span ℤ (Set.range γ) := by
    intro x hx k hk hkx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hkx
    have hsum : ∑ i, (∑ j ∈ Finset.univ.filter (fun j => σ j = i), d j) • δ i = ∑ j, d j • γ j := by
      rw [← Finset.sum_fiberwise Finset.univ σ (fun j => d j • γ j)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [(Finset.mem_filter.mp hj).2.symm, hσ j]
    have hz : ∑ i, (k * c i - ∑ j ∈ Finset.univ.filter (fun j => σ j = i), d j) • δ i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hsum, hd, mul_smul, Finset.smul_sum, sub_self]
    have hc := Fintype.linearIndependent_iff.mp hδ _ hz
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi : δ i ∈ Set.range γ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span hi)
    · have he : ∑ j ∈ Finset.univ.filter (fun j => σ j = i), d j = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        exact absurd ⟨j, by rw [← (Finset.mem_filter.mp hj).2, ← hσ j]⟩ hi
      have h7 := hc i
      rw [he, sub_zero] at h7
      rw [(mul_eq_zero.mp h7).resolve_left hk, zero_smul]
      exact Submodule.zero_mem _
  let f := ((Submodule.span ℤ (Set.range γ)).mapQ (Submodule.span ℤ (Set.range δ)) LinearMap.id hGD).restrict
    (p := Submodule.torsion ℤ (L ⧸ Submodule.span ℤ (Set.range γ)))
    (q := Submodule.torsion ℤ (L ⧸ Submodule.span ℤ (Set.range δ))) (by
      intro x hx
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
      refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
      rw [Submonoid.smul_def] at ha ⊢
      rw [← map_smul, ha, map_zero])
  refine AddSubgroup.card_dvd_of_injective f.toAddMonoidHom ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨y, hy⟩ hfy
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  have hxD : x ∈ Submodule.span ℤ (Set.range δ) := by
    have := congrArg Subtype.val hfy
    simpa [f, Submodule.Quotient.mk_eq_zero] using this
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hy
  rw [Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
  have hx := key x hxD a (nonZeroDivisors.coe_ne_zero a) ha
  ext
  simpa [Submodule.Quotient.mk_eq_zero] using hx

