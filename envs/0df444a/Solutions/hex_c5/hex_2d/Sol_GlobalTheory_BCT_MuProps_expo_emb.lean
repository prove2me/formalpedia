-- Prove2me | solution 1 for GlobalTheory.BCT.MuProps.expo_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:45:42.14029+00:00
-- url     : https://prove2.me/submissions/f172ba10-26a2-43b8-b05b-387267d5ae09

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_b0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyIdeleMapInfIdeleNegOne
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Theorems.hex_28.hex_37.Thm_GlobalTheory_BCT_MuProps_atEmb_emb
import Theorems.hex_e9.hex_93.Thm_GlobalTheory_BCT_MuProps_chiInf_expU_single
import Theorems.hex_56.hex_74.Thm_GlobalTheory_CuspRep_expo_eq_of_exp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.MuProps
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.BCT.MuProps
theorem _root_.solution {μ : HChar E} {e : InfinitePlace E → ℤ} (h : IsMu μ e) (v : InfinitePlace E) :
    expo μ v.embedding = (e v : ℂ) / 2 :=
  expo_eq_of_exp μ v.embedding _ (-(e v : ℂ) / 2) fun z => by
    rw [atEmb_emb]; exact chiInf_expU_single h v z
end GlobalTheory.BCT.MuProps
