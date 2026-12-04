-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.chart_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:04:26.567065+00:00
-- url     : https://prove2.me/submissions/d0012169-1feb-4c0e-ab7c-56d3f0da5e8a

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Theorems.hex_c4.hex_c6.Thm_GlobalTheory_CompanionTheory_ChartBijOf_inf_affine
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (hCL : ChartLaws) (K : Type) [Field K] (W Z Y : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z)
    [IsClosedImmersion i] (π : Y ⟶ Z) (d : ℕ) (V : Z.Opens) (c : BChart q i π d V) (C : ChartRings K (Sec q V) c.n d)
    (b : ∀ S : Finset (Fin d), S.Nonempty → (C.R S ≃ₐ[K] Sec (π ≫ q) (S.inf c.C)))
    (hb : ∀ (T : Finset (Fin d)) (hT : T.Nonempty) (g : Sec q V),
        b T hT (C.res (Finset.empty_subset T) (C.base.symm g)) = (π.appLE V (T.inf c.C) (inf_le_pre c hT)).hom g)
    (ht : ∀ j, C.t j = c.t j) :
    (∀ (S : Finset (Fin d)) (hS : S.Nonempty), (C.I S).map (b S hS) =
      (show Ideal (Sec (π ≫ q) (S.inf c.C)) from RingHom.ker ((pullback.snd i π).app (S.inf c.C)).hom)) ∧
    (C.I ∅).map C.base = (show Ideal (Sec q V) from RingHom.ker (i.app V).hom) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · have hS' := hS
    obtain ⟨k, hk⟩ := hS'
    have hI : C.I S = Ideal.span {C.res (Finset.empty_subset S) (C.base.symm (C.t k))} := by
      apply le_antisymm
      · unfold ChartRings.I
        rw [Ideal.span_le]
        rintro _ ⟨j, -, rfl⟩
        rw [SetLike.mem_coe, C.t_eq S k hk j]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        unfold ChartRings.I
        exact Ideal.subset_span ⟨k, Or.inr hk, rfl⟩
    rw [hI, Ideal.map_span, Set.image_singleton, hb S hS (C.t k), ht k]
    exact ((hCL K W Z Y q i π d V c).2.2.2 k (S.inf c.C) (Finset.inf_le hk)
      (inf_affine c hS)).2.2.1.symm
  · have h2 : (C.I ∅).map C.base = Ideal.span (Set.range c.t) := by
      unfold ChartRings.I
      rw [Ideal.map_span]
      congr 1
      ext y
      constructor
      · rintro ⟨_, ⟨k, -, rfl⟩, rfl⟩
        exact ⟨k, by rw [C.res_id, AlgEquiv.apply_symm_apply, ht]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨_, ⟨k, Or.inl rfl, rfl⟩, by rw [C.res_id, AlgEquiv.apply_symm_apply, ht]⟩
    rw [h2]
    exact c.ker.symm
end GlobalTheory.CompanionTheory.ChartBijOf
