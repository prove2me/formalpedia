-- Prove2me | solution 1 for GlobalTheory.quasiMeasurePreserving_subgroup_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:29:52.023618+00:00
-- url     : https://prove2.me/submissions/9825d164-45fc-4e80-8b93-91400ed8094c

import Mathlib
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndependentIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
namespace GlobalTheory
theorem _root_.solution (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (H : Subgroup G) (ν : Measure H) [SFinite ν] :
    Measure.QuasiMeasurePreserving (fun z : H × G => (z.1 : G) * z.2) (ν.prod μ) μ := by
  have hm : Measurable (Function.uncurry fun (p : H) (g : G) => (p : G) * g) :=
    (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
  have h1 : MeasurePreserving (fun z : H × G => (id z.1, (z.1 : G) * z.2)) (ν.prod μ) (ν.prod μ) :=
    MeasurePreserving.skew_product (MeasurePreserving.id ν) hm
      (Filter.Eventually.of_forall fun p => map_mul_left_eq_self μ (p : G))
  exact Measure.quasiMeasurePreserving_snd.comp h1.quasiMeasurePreserving
end GlobalTheory
