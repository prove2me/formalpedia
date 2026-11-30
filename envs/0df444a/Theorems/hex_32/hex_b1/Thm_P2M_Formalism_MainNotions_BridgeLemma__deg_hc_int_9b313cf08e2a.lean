-- Prove2me | Theorems.hex_32.hex_b1.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_hc_int_9b313cf08e2a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__deg_hc_int_9b313cf08e2a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:02:01.386162+00:00
-- url     : https://prove2.me/theorems/32b174b1-e6b0-55c2-9f60-a7f1e16be285
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  deg hc int 9b313cf08e2a: P2 M Formalism Main Notions Bridge Lemma  deg hc int 9b313cf08e2a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  deg hc int 9b313cf08e2a construction uses the P2 M Formalism Main Notions Bridge Lemma  deg hc int 9b313cf08e2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyStatementOfAbsAndVandermonde.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyStatementOfAbsAndVandermonde.lean#L21-L31

import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory

theorem P2M_Formalism_MainNotions_BridgeLemma__deg_hc_int_9b313cf08e2a {N : ℕ} {μ : Fin N → ℝ} (h : IsHCParam μ) (I : Finset (Fin N)) (x : Fin N) :
    ∃ m : ℤ, (μ + epsI I) x - ((N : ℝ) - 1) / 2 = (m : ℝ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«deg_hc_int» := P2M_Formalism_MainNotions_BridgeLemma__deg_hc_int_9b313cf08e2a
