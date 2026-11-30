-- Prove2me | solution 1 for MassDataMassesW.SplitW.continuous_second_factor_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:15:55.039139+00:00
-- url     : https://prove2.me/submissions/652b5fd8-ee19-4921-a55e-3501bb912f2f

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Theorems.hex_f7.hex_d7.Thm_MassDataMassesW_SplitW_second_factor_incl_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
section Tens
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]
section Top
variable [TopologicalSpace R1] [TopologicalSpace R2]
private theorem continuous_moduleTopology_of_semilinear {R S M N : Type*} [CommRing R] [CommRing S] [TopologicalSpace R]
    [TopologicalSpace S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [tN : TopologicalSpace N]
    [ContinuousSMul S N] [ContinuousAdd N] (g : R → S) (hg : Continuous g) (f : M →+ N)
    (hf : ∀ (a : R) (x : M), f (a • x) = g a • f x) :
    @Continuous M N (moduleTopology R M) tN f := by
  letI t : TopologicalSpace M := TopologicalSpace.induced f tN
  have h1 : @ContinuousSMul R M _ _ t := by
    constructor
    rw [continuous_induced_rng]
    have e : (f ∘ fun p : R × M => p.1 • p.2) = fun p : R × M => g p.1 • f p.2 := funext fun p => hf p.1 p.2
    rw [e]
    exact (hg.comp continuous_fst).smul (continuous_induced_dom.comp continuous_snd)
  have h2 : @ContinuousAdd M t _ := by
    constructor
    rw [continuous_induced_rng]
    have e : (f ∘ fun p : M × M => p.1 + p.2) = fun p : M × M => f p.1 + f p.2 := funext fun p => map_add f _ _
    rw [e]
    exact (continuous_induced_dom.comp continuous_fst).add (continuous_induced_dom.comp continuous_snd)
  rw [continuous_iff_le_induced]
  exact sInf_le ⟨h1, h2⟩
end Top
end Tens
end MassDataMassesW.SplitW
end
end

set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]
variable [TopologicalSpace R1] [TopologicalSpace R2]
namespace MassDataMassesW.SplitW
theorem _root_.solution : Continuous (j2 (F := F) (E := E) R1 R2) := by
  exact continuous_moduleTopology_of_semilinear (fun b : R2 => ((1, b) : R1 × R2)) (by fun_prop)
    (AddMonoidHom.mk' (j2 (F := F) (E := E) R1 R2) fun x y => by
      rw [j2, j2, j2, ← map_add, Prod.mk_add_mk, add_zero])
    (second_factor_incl_smul R1 R2)
end MassDataMassesW.SplitW
