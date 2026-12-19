-- Prove2me | Theorems.hex_3f.hex_7a.Thm_cert246Data_shared_checks
-- name    : cert246Data.shared_checks
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:17:45.668581+00:00
-- url     : https://prove2.me/theorems/3f7a9311-cc0a-5826-9cd6-b7a26a6eaa81
-- title:
--   Four consistency checks for the dimension 50 prime gap certificate
-- statement:
--   For the polynomial used in the $246$ prime gap bound, the shared data check on $272$ signatures and $1295$ labels, the signature encoding check, the erasure target check and the factorial table check through $49$ all return true.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Data/Defs.lean. Four generated checks collected as a conjunction.

import Definitions.hex_7f.hex_7b.Def_PG246_PolynomialData
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

theorem cert246Data.shared_checks :
    (cert246Kernel.dataCheck 272 1295 12 25 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.labelEnc) = Bool.true ∧
    (cert246Kernel.encCheck 272 12 12 cert246Data.sigEnc) = Bool.true ∧
    (cert246Data.eraseTargetCheck 272 25 10 1023 cert246Data.sigEnc cert246Data.eraseTargetT) = Bool.true ∧
    (cert246Kernel.factCheck 115792089237316195423570985008687907853269984665640564039457584007913129639935 49 cert246Data.factT) = Bool.true := by sorry
