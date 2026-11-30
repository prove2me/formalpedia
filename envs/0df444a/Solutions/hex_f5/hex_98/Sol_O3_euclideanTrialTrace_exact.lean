-- Prove2me | solution 1 for O3.euclideanTrialTrace_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:57:33.917795+00:00
-- url     : https://prove2.me/submissions/d1abd891-56a8-4427-bcf7-f8a25ef68363

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Theorems.hex_7a.hex_31.Thm_O3_euclideanPhaseTrace_exact
import Theorems.hex_58.hex_12.Thm_O3_finiteDataOGMGTrace_exact
import Theorems.hex_1b.hex_b5.Thm_O3_traceExact_append


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d m n : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin m → Vec d) (newIterates : Fin n → Vec d)
    (terminalDescent : Vec d) :
    TraceExact oracle
      (euclideanTrialTrace oracle y accelerated newIterates terminalDescent) := by
  exact traceExact_append (euclideanPhaseTrace_exact oracle y accelerated)
    (finiteDataOGMGTrace_exact oracle newIterates terminalDescent)
end O3
