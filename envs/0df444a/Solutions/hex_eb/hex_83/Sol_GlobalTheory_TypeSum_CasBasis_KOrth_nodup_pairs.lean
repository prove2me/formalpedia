-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.KOrth.nodup_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:53.271944+00:00
-- url     : https://prove2.me/submissions/3b89ac40-dfdd-4329-85ca-f85aaac2f638

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_5a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.KOrth
namespace GlobalTheory.TypeSum.CasBasis.KOrth
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (s : Bool) : (pairs ε s).Nodup :=
  ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _
end GlobalTheory.TypeSum.CasBasis.KOrth
