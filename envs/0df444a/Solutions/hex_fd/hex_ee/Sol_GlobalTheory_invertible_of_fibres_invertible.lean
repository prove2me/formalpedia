-- Prove2me | solution 1 for GlobalTheory.invertible_of_fibres_invertible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:20:43.370482+00:00
-- url     : https://prove2.me/submissions/ff042972-c767-4ef7-aad2-be6438fc0b1e

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_5f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleActionFractionFieldStatement
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGeneratorsResidueBasisStatement
import Definitions.hex_ea.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFreeOfMaximalIdealGeneratorStatement
import Definitions.hex_bd.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleActionOfFieldFibres
import Theorems.hex_ab.hex_23.Thm_GlobalTheory_residueField_exists_algebraMap_mul_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_44.hex_9a.Thm_GlobalTheory_T_exists_local_generators_residue_basis
import Theorems.hex_72.hex_27.Thm_GlobalTheory_T_locally_free_of_maximal_ideal_generator
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_T_module_action_fraction_field
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.RealMult.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R O : Type) [CommRing R] [CommRing O] [Module.Free ℤ O] [Module.Finite ℤ O] (M : Type)
    [AddCommGroup M] [Module R M] [Module O M] [SMulCommClass R O M] [Module.Finite R M] [Module.Projective R M],
    (∀ (K : Type) [Field K] [Algebra R K], ∃ (N : Type) (_ : AddCommGroup N) (_ : Module K N) (_ : Module O N)
      (_ : SMulCommClass K O N) (e : K ⊗[R] M ≃ₗ[K] N),
      (∀ (a : O) (m : M), e (1 ⊗ₜ (a • m)) = a • e (1 ⊗ₜ m)) ∧
      letI : Module (K ⊗[ℤ] O) N := TensorProduct.Algebra.module
      Module.Invertible (K ⊗[ℤ] O) N) →
    letI : Module (R ⊗[ℤ] O) M := TensorProduct.Algebra.module
    Module.Invertible (R ⊗[ℤ] O) M := by
  intro R O _ _ _ _ M _ _ _ _ _ _ hK
  let b := Module.Free.chooseBasis ℤ O
  refine GlobalTheory.T.locally_free_of_maximal_ideal_generator R O _ b M fun p hp => ?_
  obtain ⟨N, _, _, _, _, e, he, hinv⟩ := hK p.ResidueField
  obtain ⟨m, hm⟩ := GlobalTheory.T.module_action_fraction_field R O _ b M p.ResidueField
    (residueField_exists_algebraMap_mul_eq R p) N e he hinv
  obtain ⟨g, hg, h1, h2⟩ := GlobalTheory.T.exists_local_generators_residue_basis R M _ (fun i => b i • m) p hm
  exact ⟨g, hg, m, h1, h2⟩
end GlobalTheory
