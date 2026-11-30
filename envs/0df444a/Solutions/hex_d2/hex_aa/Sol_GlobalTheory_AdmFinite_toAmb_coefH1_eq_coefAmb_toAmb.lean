-- Prove2me | solution 1 for GlobalTheory.AdmFinite.toAmb_coefH1_eq_coefAmb_toAmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:30:49.655132+00:00
-- url     : https://prove2.me/submissions/b433f80c-2c13-4717-8e76-abebfa421077

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_aa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToAmbCoefH1EqCoefAmbToAmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmFinite
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped LaurentSeries PowerSeries
open ReciprocityTheory.Def (Z1 B1 H1)
variable {G : Type} [Group G] [TopologicalSpace G] {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    (L : Lattice (O := O) ρ) (χ : G →* Oˣ)
namespace GlobalTheory.AdmFinite
theorem _root_.solution {M : Type} [AddCommGroup M] [Module O M] (W : Representation O G M) {X X' : Type}
    [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X'] (f : X →ₗ[O] X') (c : H1 (twCoef W χ X) ⊤) :
    toAmb (twCoef W χ X') (coefH1 W χ f c) = coefAmb χ W f (toAmb (twCoef W χ X) c) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl
end GlobalTheory.AdmFinite
