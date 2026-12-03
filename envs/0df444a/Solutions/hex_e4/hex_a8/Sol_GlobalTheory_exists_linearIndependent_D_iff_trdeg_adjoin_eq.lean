-- Prove2me | solution 1 for GlobalTheory.exists_linearIndependent_D_iff_trdeg_adjoin_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:30:40.893151+00:00
-- url     : https://prove2.me/submissions/e5535bbb-b9f7-4f8a-99cd-a5bfbbcb1e66

import Mathlib
import Theorems.hex_a5.hex_a1.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_differentialIndependence__cbb5df32627f
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_5a.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_TrdegPf
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_c4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsLinearIndependentDIffTrdegAdjoinEq
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_8a.hex_85.Thm_GlobalTheory_exists_basis_kaehler_of_algebraicIndependent
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open GlobalTheory
open NumberField ReciprocityTheory.ChartRestriction.G.T0
open scoped TensorProduct
open NumberField
open scoped TensorProduct
open scoped IntermediateField.algebraAdjoinAdjoin
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution {K Ω κ : Type} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] {D : ℕ} (hD : Algebra.trdeg K Ω = D) (x : κ → Ω) :
    (∃ J : Fin D → κ, LinearIndependent Ω fun k => KaehlerDifferential.D K Ω (x (J k))) ↔
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) = D := by
  constructor
  · rintro ⟨J, hJ⟩
    have hind : AlgebraicIndependent K fun k => x (J k) := _root_.P2M_ReciprocityTheory_ChartRestriction_G_AR_differentialIndependence__cbb5df32627f K Ω D (fun k => x (J k)) hJ
    let y : Fin D → IntermediateField.adjoin K (Set.range x) :=
      fun k => ⟨x (J k), IntermediateField.subset_adjoin K _ ⟨J k, rfl⟩⟩
    have hy : AlgebraicIndependent K y :=
      AlgebraicIndependent.of_comp (IntermediateField.adjoin K (Set.range x)).val hind
    apply le_antisymm
    · rw [← hD]
      exact trdeg_le_of_injective _ (IntermediateField.adjoin K (Set.range x)).val.injective
    · simpa using hy.cardinalMk_le_trdeg
  · intro h
    set L := IntermediateField.adjoin K (Set.range x) with hL
    set s : Set L := Subtype.val ⁻¹' Set.range x with hs
    have hmem : ∀ z : L, z ∈ IntermediateField.adjoin K s := by
      intro z
      have hle : L ≤ (IntermediateField.adjoin K s).map L.val := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩,
          IntermediateField.subset_adjoin K _ ⟨i, rfl⟩, rfl⟩
      obtain ⟨m, hm, hmz⟩ := hle z.2
      rwa [show m = z from Subtype.ext hmz] at hm
    haveI : Algebra.IsAlgebraic (Algebra.adjoin K s) L := ⟨fun z => by
      have hz := isAlgebraic_algebraMap (R := IntermediateField.adjoin K s) (A := L) ⟨z, hmem z⟩
      exact IntermediateField.isAlgebraic_adjoin_iff.mp hz⟩
    obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := K) (A := L) s
    have hcard : Cardinal.mk t = D := by rw [ht.cardinalMk_eq_trdeg, h]
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp hcard
    let v : t → Ω := fun z => ((z : L) : Ω)
    have hv : AlgebraicIndependent K v := ht.1.map' (f := L.val) Subtype.val_injective
    haveI : Finite t := Finite.of_equiv _ e.symm
    have hvb : IsTranscendenceBasis K v := by
      refine hv.isTranscendenceBasis_of_lift_trdeg_le ?_ ?_
      · rw [hD]; exact Cardinal.nat_lt_aleph0 D
      · rw [hD, hcard]
    haveI := hvb.isAlgebraic_field
    haveI : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range v)) Ω :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    obtain ⟨b, hb⟩ := _root_.GlobalTheory.exists_basis_kaehler_of_algebraicIndependent hv
    have hex : ∀ k : Fin D, ∃ i, x i = (((e.symm k : t) : L) : Ω) := fun k => hts (e.symm k).2
    choose J hJ using hex
    refine ⟨J, ?_⟩
    have hfun : (fun k => KaehlerDifferential.D K Ω (x (J k))) = b ∘ e.symm := by
      funext k
      rw [Function.comp_apply, hb, hJ k]
    rw [hfun]
    exact b.linearIndependent.comp _ e.symm.injective
end _root_.GlobalTheory
end GlobalTheory
