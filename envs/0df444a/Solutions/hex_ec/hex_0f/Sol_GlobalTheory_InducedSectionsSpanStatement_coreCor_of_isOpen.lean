-- Prove2me | solution 1 for GlobalTheory.InducedSectionsSpanStatement.coreCor_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:14:35.203946+00:00
-- url     : https://prove2.me/submissions/8612e5f6-dfe6-4b52-8249-7b986bd84c57

import Mathlib
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_83.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferCocycleFormula
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferContinuousOfContinuousOn
import Definitions.hex_b3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1f
import Theorems.hex_60.hex_3e.Thm_GlobalTheory_InducedSectionsSpanStatement_corH1_res
import Theorems.hex_3e.hex_66.Thm_GlobalTheory_InducedSectionsSpanStatement_corH1_natural
import Theorems.hex_bf.hex_b7.Thm_GlobalTheory_InducedSectionsSpanStatement_actVB_tmul_one
import Theorems.hex_6e.hex_51.Thm_GlobalTheory_InducedSectionsSpanStatement_actVB_res
import Theorems.hex_e6.hex_1f.Thm_GlobalTheory_transfer_cocycle_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InducedSectionsSpanStatement
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL]
variable {K₀ K K₀' K' : Type} [Field K₀] [Field K] [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B] [Algebra K₀' BdR] [Algebra K' BdR]
    [IsScalarTower Qp K' BdR] [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
namespace GlobalTheory.InducedSectionsSpanStatement
theorem _root_.solution [IsTopologicalGroup G'] (PD : PeriodData G Qp K₀ K B BdR)
    (PD' : PeriodData G' Qp K₀' K' B BdR) (ι : G →* G') (hι : Continuous ι)
    (he : Topology.IsEmbedding ι) (ho : IsOpen (ι.range : Set G')) [ι.range.FiniteIndex]
    (hact : ∀ g b, PD.actB g b = PD'.actB (ι g) b) :
    LiftingTheory.coreCor PD PD' LL O ι hι ι.range.index := by
  haveI : Fintype (G' ⧸ ι.range) := Fintype.ofFinite _
  refine ⟨?_, corH1 ι hι he ho, corH1_res ι hι he ho, ?_, corH1_natural ι hι he ho⟩
  · rintro T _ ⟨c, ⟨hc, hc', x, hx⟩, rfl⟩
    have hz := LiftingTheory.resFun_Z1T ι hι T c c.2
    refine ⟨⟨LiftingTheory.resFun ι T c, hz⟩, ⟨hz, hz.1, x, fun g => ?_⟩, rfl⟩
    rw [actVB_res PD PD' ι hι hact]
    exact hx (ι g)
  · rintro T _ ⟨c, ⟨hc, hc', x, hx⟩, rfl⟩
    have hz := trCochain_Z1T ι hι he ho T c c.2
    have hj : ∀ g, Function.invFun ι (ι g) = g := Function.leftInverse_invFun he.injective
    refine ⟨⟨trCochain ι T c, hz⟩,
      ⟨hz, hz.1, ∑ q : G' ⧸ ι.range, actVB PD' T.ρ q.out x, fun g => ?_⟩, rfl⟩
    have h3 := (GlobalTheory.transfer_cocycle_formula LL G' _ (repVB PD' T) ι.range).2.2.1
      (fun g => c.1 (Function.invFun ι g) ⊗ₜ[Qp] (1 : B)) x (by
        rintro _ ⟨a, rfl⟩
        have := hx a
        rw [actVB_res PD PD' ι hι hact] at this
        rw [hj]
        exact this) g
    refine Eq.trans ?_ h3
    change trCochain ι T c g ⊗ₜ[Qp] (1 : B) = _
    rw [trCochain_apply, sum_tmul]
    exact Finset.sum_congr rfl fun q _ => (actVB_tmul_one PD' T _ _).symm
end GlobalTheory.InducedSectionsSpanStatement
