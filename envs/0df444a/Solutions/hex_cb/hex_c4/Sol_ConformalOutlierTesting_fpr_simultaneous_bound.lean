-- Prove2me | solution 1 for ConformalOutlierTesting.fpr_simultaneous_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:47:14.17048+00:00
-- url     : https://prove2.me/submissions/ef32d880-4590-417b-81a9-68955c074905

import Mathlib
import Definitions.hex_a3.hex_97.Def_ConformalOutlierTesting_Basic

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction

namespace ConformalOutlierTesting

theorem _root_.solution {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (b : ℕ → ℝ) (hb : IsCCVSequence n δ b) :
    ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin n => μ)
      {z | ∀ x : ℝ, cdf μ x ≤ b ((Finset.univ.filter fun j => z j ≤ x).card + 1)} := by
  classical
  have count_transport (u z : Fin n → ℝ) (x : ℝ)
      (hq : ∀ i, z i ≤ x ↔ u i ≤ cdf μ x) :
      (Finset.univ.filter fun i => z i ≤ x).card =
      (Finset.univ.filter fun i => u i ≤ cdf μ x).card := by
    simp only [hq]
  have band (u : Fin n → ℝ) (hu : ∀ k : Fin n, orderStat u k ≤ b (k.val + 1))
      (t : ℝ) (ht : t ≤ 1) :
      t ≤ b ((Finset.univ.filter fun i => u i ≤ t).card + 1) := by
    let c := (Finset.univ.filter fun i => u i ≤ t).card
    by_cases hc : c < n
    · let k : Fin n := ⟨c, hc⟩
      apply le_trans _ (hu k)
      by_contra! h
      have hin (l : Fin n) (hl : l ≤ k) : u (Tuple.sort u l) ≤ t :=
        ((Tuple.monotone_sort u) hl).trans h.le
      have hs : (Finset.Iic k).map (Tuple.sort u).toEmbedding ⊆
          Finset.univ.filter fun i => u i ≤ t := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin j (Finset.mem_Iic.mp hj)⟩
      have hh := Finset.card_le_card hs
      simp [Finset.card_map, Fin.card_Iic, k, c] at hh
    · have hc' : c ≤ n := by simpa [c] using
            (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (fun i => u i ≤ t))
      change t ≤ b (c + 1)
      rw [show c = n by omega, hb.2.1]
      exact ht
  let q (v : ℝ) := if v ∈ Ioo (0:ℝ) 1 then sInf {x : ℝ | v ≤ cdf μ x} else 0
  have inv (v x : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : q v ≤ x ↔ v ≤ cdf μ x := by
    let S := {y : ℝ | v ≤ cdf μ y}
    obtain ⟨lo,hlo⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hv.1)).exists
    obtain ⟨hi,hhi⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hv.2)).exists
    have hne : S.Nonempty := ⟨hi, hhi.le⟩
    have hbdd : BddBelow S := ⟨lo, fun y hy => by
      by_contra! hh
      exact (not_le_of_gt hlo) (hy.trans ((monotone_cdf μ) hh.le))⟩
    have hlim : v ≤ cdf μ (sInf S) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds
        (((cdf μ).right_continuous (sInf S)).mono Ioi_subset_Ici_self : ContinuousWithinAt _ _ _)
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨z,hz,hzy⟩ := (csInf_lt_iff hbdd hne).mp (show sInf S < y from hy)
      exact hz.trans ((monotone_cdf μ) hzy.le)
    simp only [q, if_pos hv]
    exact ⟨fun h => hlim.trans ((monotone_cdf μ) h), fun h => csInf_le hbdd (show x ∈ S from h)⟩
  have qm : Measurable q := by
    apply measurable_of_Iic
    intro x
    have eq : q ⁻¹' Iic x = (Ioo 0 1 ∩ Iic (cdf μ x)) ∪
        (if (0:ℝ) ≤ x then (Ioo 0 1)ᶜ else ∅) := by
      ext v
      by_cases hv : v ∈ Ioo (0:ℝ) 1
      · by_cases hx : 0 ≤ x <;> simp [hx, hv, inv v x hv, Set.mem_preimage, Set.mem_Iic]
      · have hq : q v = 0 := by simp only [q, if_neg hv]
        by_cases hx : 0 ≤ x <;> simp [hq, hx, hv, Set.mem_preimage]
    rw [eq]
    split <;> measurability
  have interior : ∀ᵐ v ∂unifLaw, v ∈ Ioo (0:ℝ) 1 := by
    rw [unifLaw, ← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  haveI : IsProbabilityMeasure unifLaw := ⟨by simp [unifLaw, Real.volume_Icc]⟩
  have qpres : MeasurePreserving q unifLaw μ := by
    refine ⟨qm, Measure.ext_of_Iic _ _ fun x => ?_⟩
    rw [Measure.map_apply qm measurableSet_Iic]
    have heq : q ⁻¹' Iic x =ᵐ[unifLaw] Iic (cdf μ x) := by
      filter_upwards [interior] with v hv using propext (inv v x hv)
    rw [measure_congr heq, unifLaw, Measure.restrict_apply measurableSet_Iic]
    have he : Iic (cdf μ x) ∩ Icc (0:ℝ) 1 = Icc 0 (cdf μ x) := by
      ext v
      simp only [Set.mem_inter_iff, mem_Iic, mem_Icc]
      constructor <;> intro h <;> grind [cdf_le_one μ x]
    rw [he, Real.volume_Icc, sub_zero, ofReal_cdf]
  have pp := measurePreserving_pi (fun _ : Fin n => unifLaw) (fun _ => μ) (fun _ => qpres)
  refine hb.2.2.2.2.trans ?_
  rw [← pp.map_eq]
  apply le_trans _ (Measure.le_map_apply pp.measurable.aemeasurable _)
  apply measure_mono_ae
  have hi : ∀ᵐ u ∂(Measure.pi fun _ : Fin n => unifLaw), ∀ i, u i ∈ Ioo (0:ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => unifLaw) i).quasiMeasurePreserving.ae interior
  filter_upwards [hi] with u hu
  intro hs x
  rw [count_transport u _ x (fun i => inv _ x (hu i))]
  exact band u hs _ (cdf_le_one μ x)

end ConformalOutlierTesting
