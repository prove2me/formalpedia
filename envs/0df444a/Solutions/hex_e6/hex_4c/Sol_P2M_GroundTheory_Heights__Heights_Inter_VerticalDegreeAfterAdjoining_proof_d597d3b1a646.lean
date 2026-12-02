-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_VerticalDegreeAfterAdjoining_proof_d597d3b1a646
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:36:26.51617+00:00
-- url     : https://prove2.me/submissions/607b142c-be16-4a36-a6c5-61c95c90f646

import Mathlib
import Definitions.hex_0c.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherSide
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_52.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StRankAdjoinFrac
import Definitions.hex_63.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFnDegAdjoin
import Definitions.hex_1c.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StChartScalingIndep
import Definitions.hex_10.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StAdjoinIndepRelfinrank
import Definitions.hex_8a.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFinrankAdjoinRange
import Definitions.hex_cc.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ChartCongr
import Theorems.hex_e2.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Inter_VerticalDegreeAfterAdjoining_chart_congr_8f517aba47f5
import Theorems.hex_fa.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_mem_map_red_iff_50299f2085c4
import Theorems.hex_38.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_red_surjective_25202236fa05
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
namespace GroundTheory.Heights₂.Heights.Inter
namespace VerticalDegreeAfterAdjoining
theorem _root_.solution (hA : RankAdjoinFrac.Statement) (hB : FnDegAdjoin.Statement)
    (hT : ChartScalingIndep.Statement) (hC : AdjoinIndepRelfinrank.Statement)
    (hD : FinrankAdjoinRange.Statement) : VerticalDegreeAfterAdjoining.Statement := by
  intro K _ ι _ K' _ ι' _ κ v p _ W' n i' hv hp hW _ hc G'

  have hpΩ : ((p : ℕ) : G'.Φ') = 0 := by
    have h : ((p : ℕ) : MRing ι') ∈ RingHom.ker (aeval G'.x' : MRing ι' →ₐ[ℤ] G'.Φ') := G'.genericFibre_ker_target.symm ▸ hp
    rwa [RingHom.mem_ker, map_natCast] at h
  have : CharP G'.Φ' p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hpΩ
  have : CharP G'.Φ p := ((algebraMap G'.Φ G'.Φ').charP_iff_charP p).2 inferInstance
  let : Algebra (ZMod p) G'.Φ' := ZMod.algebra _ p
  let : Algebra (ZMod p) G'.Φ := ZMod.algebra _ p
  have : IsScalarTower (ZMod p) G'.Φ G'.Φ' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)

  have hker : RingHom.ker (aeval G'.x' : MRingOver (ZMod p) ι' →ₐ[ZMod p] G'.Φ') =
      W'.map (MvPolynomial.map (Int.castRingHom (ZMod p))) := by
    ext g
    obtain ⟨f, rfl⟩ := PointVertical.red_surjective (ι := ι') p g
    have e : aeval G'.x' (MvPolynomial.map (Int.castRingHom (ZMod p)) f) = aeval G'.x' f := by
      rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
    rw [PointVertical.mem_map_red_iff p hp, RingHom.mem_ker, e, ← RingHom.mem_ker, G'.genericFibre_ker_target]
  rw [← hker] at hW hc ⊢
  have hx : ∀ k', G'.x' ⟨k', i' k'⟩ ≠ 0 := fun k' h => hc k' (by rw [RingHom.mem_ker, aeval_X, h])
  have hmh := hW.1.2.1

  let y' : (Σ k', ι' k') → G'.Φ' := fun q => G'.x' q / G'.x' ⟨q.1, i' q.1⟩
  let t : K → G'.Φ' := fun k => G'.x' ⟨κ k, i' (κ k)⟩
  let Φ₁ := (IsScalarTower.toAlgHom (ZMod p) G'.Φ G'.Φ').fieldRange
  let L₀ := IntermediateField.adjoin (ZMod p) (Set.range (y' ∘ v))
  let L := IntermediateField.adjoin (ZMod p) (Set.range y')
  let E := IntermediateField.adjoin (ZMod p) (Set.range t)
  have mono : ∀ {A B : Set G'.Φ'}, A ⊆ B → IntermediateField.adjoin (ZMod p) A ≤ IntermediateField.adjoin (ZMod p) B :=
    fun h => IntermediateField.adjoin_le_iff.2 (h.trans (IntermediateField.subset_adjoin _ _))
  have hchart : ∀ q : Σ k, ι k, G'.x' ⟨(v q).1, i' (v q).1⟩ = t q.1 :=
    fun q => VerticalDegreeAfterAdjoining.chart_congr G'.x' i' (hv.2.2.1 q)
  have hmem : ∀ c, algebraMap G'.Φ G'.Φ' c ∈ Φ₁ := fun c => AlgHom.mem_fieldRange.2 ⟨c, rfl⟩
  have ht1 : ∀ k, t k ∈ Φ₁ := fun k => by
    obtain ⟨p₀, h⟩ := hv.2.2.2 ⟨κ k, i' (κ k)⟩ ⟨k, rfl⟩
    show G'.x' ⟨κ k, i' (κ k)⟩ ∈ Φ₁
    rw [← h, G'.compat]
    exact hmem _
  have hyv : ∀ q, y' (v q) ∈ Φ₁ := fun q => by
    show G'.x' (v q) / G'.x' ⟨(v q).1, i' (v q).1⟩ ∈ Φ₁
    rw [hchart, G'.compat]
    exact div_mem (hmem _) (ht1 q.1)
  have hL₀E : L₀ ⊔ E = Φ₁ := by
    refine le_antisymm (sup_le (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)) ?_
    · rintro _ ⟨q, rfl⟩
      exact hyv q
    · rintro _ ⟨k, rfl⟩
      exact ht1 k
    · intro z hz
      obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      obtain ⟨f, g, -, rfl⟩ := G'.gen c
      have hpoly : ∀ f : MRing ι, algebraMap G'.Φ G'.Φ' (aeval G'.x f) ∈ L₀ ⊔ E := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C a =>
          rw [aeval_C, ← IsScalarTower.algebraMap_apply, algebraMap_int_eq, eq_intCast]
          exact intCast_mem _ a
        | add f g hf hg =>
          rw [map_add, map_add]
          exact add_mem hf hg
        | mul_X f q hf =>
          rw [map_mul, map_mul, aeval_X, ← G'.compat]
          refine mul_mem hf ?_
          have hq : G'.x' (v q) = y' (v q) * t q.1 := by
            show _ = G'.x' (v q) / G'.x' ⟨(v q).1, i' (v q).1⟩ * t q.1
            rw [hchart, div_mul_cancel₀ _ (hx (κ q.1))]
          rw [hq]
          exact mul_mem ((le_sup_left : L₀ ≤ L₀ ⊔ E) (IntermediateField.subset_adjoin _ _ ⟨q, rfl⟩))
            ((le_sup_right : E ≤ L₀ ⊔ E) (IntermediateField.subset_adjoin _ _ ⟨q.1, rfl⟩))
      show IsScalarTower.toAlgHom (ZMod p) G'.Φ G'.Φ' (aeval G'.x f / aeval G'.x g) ∈ L₀ ⊔ E
      rw [map_div₀]
      exact div_mem (hpoly f) (hpoly g)
  have hLE : L ⊔ E = Φ₁ ⊔ IntermediateField.adjoin (ZMod p)
      (Set.range fun q : Σ k : FibreBlock κ, ι' k.1 => G'.x' ⟨q.1.1, q.2⟩ / G'.x' ⟨q.1.1, i' q.1.1⟩) := by
    refine le_antisymm (sup_le (IntermediateField.adjoin_le_iff.2 ?_)
      (((le_sup_right : E ≤ L₀ ⊔ E).trans hL₀E.le).trans le_sup_left)) (sup_le ?_ ?_)
    · rintro _ ⟨q, rfl⟩
      by_cases hq : q.1 ∈ Set.range κ
      · obtain ⟨r, rfl⟩ := hv.2.2.2 q hq
        exact (le_sup_left : Φ₁ ≤ _) (hyv r)
      · exact (le_sup_right : IntermediateField.adjoin _ _ ≤ _)
          (IntermediateField.subset_adjoin _ _ ⟨⟨⟨q.1, hq⟩, q.2⟩, rfl⟩)
    · rw [← hL₀E]
      exact sup_le_sup_right (mono (Set.range_comp_subset_range v y')) E
    · refine (mono ?_).trans le_sup_left
      rintro _ ⟨q, rfl⟩
      exact ⟨⟨q.1.1, q.2⟩, rfl⟩

  have hindep : AlgebraicIndependent L t := (hT (ZMod p) G'.Φ' K' ι' G'.x' i' hx hmh).comp κ hv.1
  refine Eq.trans (hB (ZMod p) G'.Φ' K ι K' ι' v G'.x' i' hx hmh)
    (Eq.trans (hA (ZMod p) G'.Φ' _ _ (Set.range_comp_subset_range v y')) ?_)
  rw [← hC (ZMod p) G'.Φ' L₀ L K t (mono (Set.range_comp_subset_range v y')) hindep, hD (ZMod p) G'.Φ G'.Φ']
  change IntermediateField.relfinrank (L₀ ⊔ E) (L ⊔ E) = _
  rw [hL₀E, hLE]
end VerticalDegreeAfterAdjoining
end GroundTheory.Heights₂.Heights.Inter
