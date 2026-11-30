-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.Kc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:21:33.666881+00:00
-- url     : https://prove2.me/submissions/a15ef1ac-1dd7-44ce-a38f-4b6db02bee31

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_5f.hex_c5.Thm_UpperTheory_V_Hi_GlAx_Kc_zero
import Theorems.hex_32.hex_bb.Thm_UpperTheory_V_Hi_GlAx_Kc_anti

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
theorem _root_.solution (c : ℕ) : Kc k n c ≤ KO k (Fin n) := Kc_zero (k := k) (n := n) ▸ Kc_anti (Nat.zero_le c)
end UpperTheory.V.Hi.GlAx
