-- Prove2me | solution 1 for GlobalTheory.T.cm_abelian_type_propagation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:33:47.187225+00:00
-- url     : https://prove2.me/submissions/a4e73524-dad9-4d50-8f61-55c426c7e7a4

import Mathlib
import Definitions.hex_87.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianTypePropagation
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianTypePropagationStatement
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_19.hex_7b.Thm_GlobalTheory_GroupBplus_Closed_exists_isPropG
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.GroupBplus
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (t : SAB H (Sp k)), IsOfType Dw t → ∃ GG act pol θ ε τ, IsPropG (p := p) Dw t GG act pol θ ε τ := by
  first | exact @GlobalTheory.GroupBplus.Closed.exists_isPropG | exact GlobalTheory.GroupBplus.Closed.exists_isPropG | (intros; apply GlobalTheory.GroupBplus.Closed.exists_isPropG <;> assumption)
end _root_.GlobalTheory.T
