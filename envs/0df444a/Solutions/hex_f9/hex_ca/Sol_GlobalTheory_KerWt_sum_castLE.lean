-- Prove2me | solution 1 for GlobalTheory.KerWt.sum_castLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:47.653893+00:00
-- url     : https://prove2.me/submissions/9bd5d9ec-8704-4997-8256-626e4fba5ae5

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b n : ℕ}
namespace GlobalTheory.KerWt
theorem _root_.solution {M : Type} [AddCommMonoid M] (h : a ≤ b) (f : Fin b → M) (h0 : ∀ r : Fin b, a ≤ r.1 → f r = 0) :
    ∑ r, f r = ∑ r : Fin a, f (Fin.castLE h r) := by
  have e : ∑ r : Fin a, f (Fin.castLE h r) = ∑ r ∈ Finset.univ.map (Fin.castLEEmb h), f r := by
    rw [Finset.sum_map]; rfl
  rw [e]
  refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => h0 r ?_).symm
  by_contra hlt
  exact hr (Finset.mem_map.2 ⟨⟨r.1, not_le.1 hlt⟩, Finset.mem_univ _, rfl⟩)
end GlobalTheory.KerWt
