-- Prove2me | solution 3 for Formalism.L2.PT.convOf_gen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:32:23.774488+00:00
-- url     : https://prove2.me/submissions/6019895e-fa12-4144-ab15-a93b6ad2d21c

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}
theorem solution (T : Formalism.L2.NormalizedTypesCompatibility D jE) (k : Fin 2) :
    haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    (convOf T k).gen = T.ζ k := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D.host.g_prime; try unfold convOf; try unfold gen; first | rfl | omega | ring | norm_num | simp_all | grind)
