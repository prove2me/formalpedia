-- Prove2me | Theorems.hex_46.hex_ce.Thm_GlobalTheory_T_divisor_det_omega_sym_sum
-- name    : GlobalTheory.T.divisor_det_omega_sym_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:32:19.617478+00:00
-- url     : https://prove2.me/theorems/46ce501f-d426-5bcb-84d0-3229c1e8ac26
-- title:
--   T: divisor det omega sym sum
-- statement:
--   The T construction uses the divisor det omega sym sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorDetOmegaSymSumStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorDetOmegaSymSumStatement.lean#L8-L9

import Mathlib
import Definitions.hex_21.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorDetOmegaSymSum
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_81.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorDetOmegaSymSumStatement
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.divisor_det_omega_sym_sum : ∀ (D : D7) (O : Setup D) (c : O.s.Comp), (O.adl0 c (detOmSym D.host.E (D.R.f * O.N))).D = ∑ k : Fin (D.R.f * O.N), (-1 : ℤ) • (O.adl0 c (Finsupp.single (ArIn.ind ∅, none, Sum.inr (k : ℕ)) 1)).D := by sorry
