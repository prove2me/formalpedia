-- Prove2me | solution 1 for GlobalTheory.formalAlgebraisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:07:34.640686+00:00
-- url     : https://prove2.me/submissions/58609c32-8acb-4069-99a0-3cbe5d02906d

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_05.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationMorphismsStatement
import Definitions.hex_8e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraisationProperFormalSchemeAmpleBundleStatement
import Definitions.hex_06.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisation
import Theorems.hex_46.hex_9a.Thm_GlobalTheory_T_algebraisation_properFormalScheme_ampleBundle
import Theorems.hex_9b.hex_f3.Thm_P2M_GlobalTheory_T_formalAlgebraisation_morphisms__301fe0607e0f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.FormalAlgebraisation :=
  ⟨GlobalTheory.T.formalAlgebraisation_morphisms', GlobalTheory.T.algebraisation_properFormalScheme_ampleBundle⟩
end GlobalTheory
