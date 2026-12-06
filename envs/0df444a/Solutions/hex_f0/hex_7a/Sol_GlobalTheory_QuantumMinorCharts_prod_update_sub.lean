-- Prove2me | solution 1 for GlobalTheory.QuantumMinorCharts.prod_update_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:13.73353+00:00
-- url     : https://prove2.me/submissions/80e30370-8fff-4d2f-b13d-3af0bd7ea619

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
variable {A : Type} [Ring A]
namespace GlobalTheory.QuantumMinorCharts
theorem _root_.solution {n : ℕ} (f : Fin n → A) (k : Fin n) (y z : A) :
    (List.ofFn (Function.update f k (y - z))).prod =
      (List.ofFn (Function.update f k y)).prod - (List.ofFn (Function.update f k z)).prod :=
  (MultilinearMap.mkPiAlgebraFin ℤ n A).map_update_sub f k y z
end GlobalTheory.QuantumMinorCharts
