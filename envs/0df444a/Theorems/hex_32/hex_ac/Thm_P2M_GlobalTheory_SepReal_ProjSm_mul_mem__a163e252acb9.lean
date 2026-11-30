-- Prove2me | Theorems.hex_32.hex_ac.Thm_P2M_GlobalTheory_SepReal_ProjSm_mul_mem__a163e252acb9
-- name    : P2M_GlobalTheory_SepReal_ProjSm_mul_mem__a163e252acb9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:14:26.295315+00:00
-- url     : https://prove2.me/theorems/32ac378a-6804-528c-9f19-d46250d3e63e
-- title:
--   P2 M Global Theory Sep Real Proj Sm mul mem  a163e252acb9: P2 M Global Theory Sep Real Proj Sm mul mem  a163e252acb9
-- statement:
--   The P2 M Global Theory Sep Real Proj Sm mul mem  a163e252acb9 construction uses the P2 M Global Theory Sep Real Proj Sm mul mem  a163e252acb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProjectionSmooth.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProjectionSmooth.lean#L15-L19

import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.ProjSm
variable {m : ℕ}

theorem P2M_GlobalTheory_SepReal_ProjSm_mul_mem__a163e252acb9 {ε : Fin m → Bool} {g h : Mat m} (hg : g ∈ UJset ε) (hh : h ∈ UJset ε) : g * h ∈ UJset ε := by sorry

alias «GlobalTheory».«SepReal».«ProjSm».«mul_mem'» := P2M_GlobalTheory_SepReal_ProjSm_mul_mem__a163e252acb9
