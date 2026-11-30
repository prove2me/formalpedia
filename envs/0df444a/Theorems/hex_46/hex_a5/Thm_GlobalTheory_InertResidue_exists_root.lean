-- Prove2me | Theorems.hex_46.hex_a5.Thm_GlobalTheory_InertResidue_exists_root
-- name    : GlobalTheory.InertResidue.exists_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:35:20.876909+00:00
-- url     : https://prove2.me/theorems/46a5137b-4635-5e4d-8e68-97645fec7b66
-- title:
--   Inert Residue: exists root
-- statement:
--   The Inert Residue construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsNormCmPrimeInertPrimeSign.lean#L60-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsNormCmPrimeInertPrimeSign.lean#L60-L82

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_36.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSign
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.InertResidue

theorem GlobalTheory.InertResidue.exists_root (D : D7) (n : ℕ) (b : D.host.E) (hb : b ^ 2 = -(n : D.host.E)) :
    ∃ r : 𝓞 D.host.E, r ^ 2 = ((-(n : ℤ) : ℤ) : 𝓞 D.host.E) ∧ D.host.conj • r = -r := by sorry
