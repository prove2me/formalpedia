-- Prove2me | solution 1 for GlobalTheory.T.placeComponent_eq_one_iff_components_over_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:32:03.574487+00:00
-- url     : https://prove2.me/submissions/6e1d9f97-8426-41ea-9042-ed1bd4e0fd9d

import Mathlib
import Definitions.hex_3a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentEqOneIffComponentsOverEqOne
import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_c3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentEqOneIffComponentsOverEqOneStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_1d.hex_10.Thm_GlobalTheory_AfIsoPrV_prV_eq_one_iff_afIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (z : AfE F E), Formalism.UG.prV (E := E) v z = 1 ↔ ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) = v → GlobalTheory.Mem.Col2.afIso F E z P = 1 := by
  first | exact @GlobalTheory.AfIsoPrV.prV_eq_one_iff_afIso | exact GlobalTheory.AfIsoPrV.prV_eq_one_iff_afIso | (intros; apply GlobalTheory.AfIsoPrV.prV_eq_one_iff_afIso <;> assumption)
end _root_.GlobalTheory.T
