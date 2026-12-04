-- Prove2me | Theorems.hex_01.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rhoK_single_scalar
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rhoK_single_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:09:29.424264+00:00
-- url     : https://prove2.me/theorems/01014910-ad4e-5893-ad16-75146455544c
-- title:
--   Trace Integrality: rho K single scalar
-- statement:
--   The Trace Integrality construction uses the rho K single scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L187-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L187-L200

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rhoK_single_scalar (lam : ι → DomWeight n) (τ : ι) (t : Kˣ) :
    rhoK lam (Pi.mulSingle τ (brpSc K t)) = ((t : K) ^ wsum (lam τ)) • (1 : Module.End K (VV K lam)) := by sorry
