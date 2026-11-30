-- Prove2me | solution 1 for MassDataMassesW.SplitW.continuous_haMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:58:05.096879+00:00
-- url     : https://prove2.me/submissions/aabee843-5fd3-48c5-9a6a-9092ce155369

import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace MassDataMassesW.SplitW
theorem _root_.solution {R R' : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] [CommRing R']
    [Algebra F R'] [TopologicalSpace R'] (φ : R →ₐ[F] R') (hφ : Continuous (tensMap (E := E) φ)) :
    Continuous (haMap σ J φ) := by
  refine continuous_induced_rng.2 ?_
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun g : HA R σ J =>
        ((HA.mat R σ J g : GL (Fin n) (R ⊗[F] E)) : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :=
      Units.continuous_val.comp continuous_subtype_val
    exact hc.matrix_map hφ
  · have hc : Continuous fun g : HA R σ J =>
        (((HA.mat R σ J g)⁻¹ : GL (Fin n) (R ⊗[F] E)) : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :=
      Units.continuous_coe_inv.comp continuous_subtype_val
    exact hc.matrix_map hφ
end MassDataMassesW.SplitW
