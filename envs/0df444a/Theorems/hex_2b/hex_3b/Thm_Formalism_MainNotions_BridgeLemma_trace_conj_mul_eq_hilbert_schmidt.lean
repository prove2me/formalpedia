-- Prove2me | Theorems.hex_2b.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_trace_conj_mul_eq_hilbert_schmidt
-- name    : Formalism.MainNotions.BridgeLemma.trace_conj_mul_eq_hilbert_schmidt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:31.475904+00:00
-- url     : https://prove2.me/theorems/2b3b868f-1a3b-5bb0-95f5-2b017fca6492
-- title:
--   Bridge Lemma: trace conj mul eq hilbert schmidt
-- statement:
--   The Bridge Lemma construction uses the trace conj mul eq hilbert schmidt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L728-L734
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L728-L734

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.BridgeLemma.trace_conj_mul_eq_hilbert_schmidt (g : Matrix (Fin n) (Fin n) ℂ) : (g.conjTranspose * g).trace = ((Formalism.REAL.hs g : ℝ) : ℂ) := by sorry
