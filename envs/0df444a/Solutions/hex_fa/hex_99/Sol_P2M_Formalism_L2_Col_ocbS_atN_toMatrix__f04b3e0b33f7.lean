-- Prove2me | solution 1 for P2M_Formalism_L2_Col_ocbS_atN_toMatrix__f04b3e0b33f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:44:46.543544+00:00
-- url     : https://prove2.me/submissions/0e8cb1ca-1a49-41e7-ae38-8cbb6eeafdb4

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_c3.hex_75.Thm_Formalism_L2_Col_ocbS_eN_single
import Theorems.hex_5b.hex_3f.Thm_Formalism_L2_Col_ocbS_atN_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]
namespace Formalism.L2.Col
theorem _root_.solution {a b : ℕ} (f : (Fin a → k) →ₗ[k] (Fin b → k)) (i : Fin b) (j : Fin a) :
    LinearMap.toMatrix' f i j = Loc.atN (f (Loc.eN k a j.1)) i.1 := by
  rw [LinearMap.toMatrix'_apply, ocbS_eN_single j.2, ocbS_atN_of_lt _ i.2]
end Formalism.L2.Col
