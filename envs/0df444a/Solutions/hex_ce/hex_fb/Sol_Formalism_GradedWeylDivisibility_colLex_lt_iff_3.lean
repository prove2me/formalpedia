-- Prove2me | solution 3 for Formalism.GradedWeylDivisibility.colLex_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:06:50.97735+00:00
-- url     : https://prove2.me/submissions/666c15ed-cc6a-4455-abdb-3eaef75de2f1

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_39.hex_1e.Def_Formalism_GradedWeylDivisibility_StatementC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
open scoped MonomialOrder
theorem solution {r n : ℕ} {c d : Fin r × Fin n →₀ ℕ} :
    c ≺[colLex r n] d ↔ toLex (Finsupp.domCongr (cmIdx r n) c) < toLex (Finsupp.domCongr (cmIdx r n) d) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold colLex; try unfold toLex; try unfold Finsupp.domCongr; first | tauto | simp_all | grind | aesop)
