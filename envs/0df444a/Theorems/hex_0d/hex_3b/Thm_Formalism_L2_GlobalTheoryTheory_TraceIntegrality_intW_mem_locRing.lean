-- Prove2me | Theorems.hex_0d.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_intW_mem_locRing
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.intW_mem_locRing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:33:09.516315+00:00
-- url     : https://prove2.me/theorems/0d3b2ff3-5922-53d3-aa7a-94f1908a6894
-- title:
--   Trace Integrality: int W mem loc Ring
-- statement:
--   The Trace Integrality construction uses the int W mem loc Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CoeffMemOfIntSpanAt.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CoeffMemOfIntSpanAt.lean#L131-L138

import Definitions.hex_1c.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdLinkOfArchimedean
import Definitions.hex_a2.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BcBasisApply
import Mathlib
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_43.hex_4e.Def_Formalism_LocalToGlobal_Columns_TwistedLocalisationComparable
import Definitions.hex_a9.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CoeffMemOfIntSpanAt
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.intW_mem_locRing (w : D.what₂.places.Pl) {x : D.what₂.LL} (hx : x ∈ intW D.what₂.places w) : x ∈ locRing (D.plEq w) := by sorry
