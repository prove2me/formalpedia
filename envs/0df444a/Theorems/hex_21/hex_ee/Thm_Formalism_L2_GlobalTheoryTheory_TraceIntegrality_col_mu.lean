-- Prove2me | Theorems.hex_21.hex_ee.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_col_mu
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.col_mu
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:57:16.218635+00:00
-- url     : https://prove2.me/theorems/21eee9ff-ec41-5c6f-ab5b-c75440f5f3f6
-- title:
--   Trace Integrality: col mu
-- statement:
--   The Trace Integrality construction uses the col mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColSlope.lean#L82-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColSlope.lean#L82-L116

import Mathlib
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u) (hTV : TSpan D.what₂.LL ((D.fm u).lam 0) = VV D.what₂.LL ((D.fm u).lam 0))
include hTV

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.col_mu (Z : ZBasis ((D.fm u).lam 0)) [Nonempty Z.J0] :
    ((Fintype.card Z.J0 : ℝ) * Fintype.card ((D.mem u).C.cls 0)) * ((D.fm u).lat 0).mu =
      -((Fintype.card ((D.mem u).C.cls 0) : ℝ) * Real.log (gramZ ((D.fm u).lam 0) Z).det) +
        ∑ c, ∑ τ, ((wsum ((D.fm u).lam 0 τ) * (Fintype.card Z.J0 : ℤ) : ℤ) : ℝ) * (CV.Q c τ).mu := by sorry
