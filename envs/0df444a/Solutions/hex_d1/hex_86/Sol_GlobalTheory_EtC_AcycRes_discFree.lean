-- Prove2me | solution 1 for GlobalTheory.EtC.AcycRes.discFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T00:15:47.870975+00:00
-- url     : https://prove2.me/submissions/6f4314d3-d16c-43c0-8358-b66deaea9986

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExactStatement
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheafStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_e6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorialStatement
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsBasicStatement
import Definitions.hex_d4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyTrivialOfTermsDegreeZeroStatement
import Definitions.hex_52.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafCohomologyClassSubsingletonOfAcyclicBoundedStatement
import Definitions.hex_b0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeTermsSheafExtSubsingletonStatement
import Definitions.hex_1a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIsoStatement
import Definitions.hex_9a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicResolutionComputesEtaleCohomology
import Theorems.hex_b7.hex_53.Thm_GlobalTheory_T_exists_natural_homotopyEquiv_chains_constant_presheaf
import Theorems.hex_38.hex_1b.Thm_GlobalTheory_T_hypercohomologyPullbackPushforward_functorial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.AcycRes
namespace GlobalTheory.EtC.AcycRes
theorem _root_.solution {R : Type} [CommRing R] (P : PSh) (X : Shv R) (i : ℤ) (h : Subsingleton (H R (disc.obj P) X i)) :
    Subsingleton (CohomologyClass (sgl ((free R).obj P)) (res R X) i) := by
  obtain ⟨e, -, -⟩ := GlobalTheory.T.exists_natural_homotopyEquiv_chains_constant_presheaf R
  obtain ⟨hid, hcomp, -, -, hhtpy⟩ := GlobalTheory.T.hypercohomologyPullbackPushforward_functorial R
  have key : ∀ z, cpull (e P).hom (res R X) i (cpull (e P).inv (res R X) i z) = z := by
    intro z
    rw [← hcomp, (hhtpy _ _ ⟨(e P).homotopyHomInvId⟩ (res R X) i).1]
    exact (hid _ _ _ z).1
  refine ⟨fun x y => ?_⟩
  rw [← key x, ← key y, h.elim (cpull (e P).inv (res R X) i x)]
end GlobalTheory.EtC.AcycRes
