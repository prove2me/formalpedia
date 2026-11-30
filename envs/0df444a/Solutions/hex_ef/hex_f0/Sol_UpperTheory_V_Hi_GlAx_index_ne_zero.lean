-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.index_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:17:10.447776+00:00
-- url     : https://prove2.me/submissions/cc46ed75-9f0c-4411-85b3-0352c2fe544e

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_87.hex_47.Thm_UpperTheory_V_Hi_GlAx_Kc_index

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution (c : ℕ) {H H' : Subgroup (GL (Fin n) k)} (hH : H ≤ KO k (Fin n)) (h : Kc k n c ⊓ H ≤ H') :
    H'.relIndex H ≠ 0 := fun h0 =>
  Kc_index c hH (by rw [← Subgroup.inf_relIndex_right]; exact Subgroup.relIndex_eq_zero_of_le_left h h0)
end UpperTheory.V.Hi.GlAx
