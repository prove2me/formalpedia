-- Prove2me | solution 1 for GlobalTheory.SlopeGal.span_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:33.467979+00:00
-- url     : https://prove2.me/submissions/09da7d9c-2e9f-4be1-8412-9e1c8031894c

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt
variable (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
namespace GlobalTheory.SlopeGal
theorem _root_.solution [IsGalois K K'] :
    Submodule.span K' (Set.range fun g : K' ≃ₐ[K] K' => (g.toLinearMap : K' →ₗ[K] K')) = ⊤ := by
  haveI : Module.Finite K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  have h1 : LinearIndependent K' fun g : K' ≃ₐ[K] K' => (g.toLinearMap : K' →ₗ[K] K') :=
    (linearIndependent_toLinearMap K K' K').comp (fun g : K' ≃ₐ[K] K' => (g : K' →ₐ[K] K'))
      AlgEquiv.coe_algHom_injective
  refine h1.span_eq_top_of_card_eq_finrank' ?_
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_linearMap_self]
end GlobalTheory.SlopeGal
