-- Prove2me | Theorems.hex_36.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_intCast_mem_intW
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.intCast_mem_intW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:48.637485+00:00
-- url     : https://prove2.me/theorems/362a5b92-2596-541e-82eb-dda6cb70d4bb
-- title:
--   Trace Integrality: int Cast mem int W
-- statement:
--   The Trace Integrality construction uses the int Cast mem int W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColLoc.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColLoc.lean#L102-L105

import Mathlib
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_27.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PTenFrames
import Definitions.hex_db.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
attribute [instance] ZBasis.fin ZBasis.dec
variable (D : D7)
variable {D}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.intCast_mem_intW (w : D.what₂.places.Pl) (z : ℤ) : (z : D.what₂.LL) ∈ intW D.what₂.places w := by sorry
