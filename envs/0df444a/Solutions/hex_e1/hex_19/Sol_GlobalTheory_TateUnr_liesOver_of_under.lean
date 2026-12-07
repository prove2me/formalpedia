-- Prove2me | solution 1 for GlobalTheory.TateUnr.liesOver_of_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:32:44.256971+00:00
-- url     : https://prove2.me/submissions/3ad0527a-4058-4fb7-9f2c-a8ba658a4132

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_36.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAbsNormProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
open GlobalTheory GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TateUnr
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} (h : w.under (𝓞 F) = v) :
    w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← h, HeightOneSpectrum.under_asIdeal]⟩
end GlobalTheory.TateUnr
