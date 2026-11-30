-- Prove2me | solution 1 for Formalism.QuantumDeterminants.ioE_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T15:22:45.920059+00:00
-- url     : https://prove2.me/submissions/a976ec17-9d19-4085-9099-4082dc9e7586

import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_9a.hex_e4.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOCentral
import Theorems.hex_15.hex_de.Thm_Formalism_QuantumDeterminants_ioT_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.QuantumDeterminants
theorem _root_.solution {F : Matrix (Fin n) (Fin n) ℂ → E} {x : ioS ε E} (h : IORep F x.1) (a b : Fin n) :
    IORep (EabV ε a b F) (ioE ε E a b x).1 :=
  ioT_rep h a b
end Formalism.QuantumDeterminants
