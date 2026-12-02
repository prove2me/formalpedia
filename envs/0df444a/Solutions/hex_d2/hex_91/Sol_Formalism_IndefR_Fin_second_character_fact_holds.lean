-- Prove2me | solution 1 for Formalism.IndefR.Fin.second_character_fact_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:15:05.537339+00:00
-- url     : https://prove2.me/submissions/68cc57a9-e33d-43c5-8a91-b757ccd29c59

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Theorems.hex_80.hex_ef.Thm_Formalism_IndefR_Fin_U1_second_character_fact_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin
namespace Formalism.IndefR.Fin
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.IndefR.InjectiveDecompositionAction.SecondCharacterFact D := U1.second_character_fact_holds D
end Formalism.IndefR.Fin
