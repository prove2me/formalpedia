-- Prove2me | Theorems.hex_09.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_localization_eq_of_locBasis
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.localization_eq_of_locBasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:56:32.418234+00:00
-- url     : https://prove2.me/theorems/09cc3b7a-05c7-519a-bda0-361885e2dfe3
-- title:
--   Trace Integrality: localization eq of loc Basis
-- statement:
--   The Trace Integrality construction uses the localization eq of loc Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColFin.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColFin.lean#L99-L104

import Mathlib
import Definitions.hex_db.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColLoc
import Definitions.hex_88.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColFin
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
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.localization_eq_of_locBasis (w : D.what₂.places.Pl) (Q : HLat D.what₂.LL) {n : ℕ} (e : Q.ι ≃ Fin n)
    (γ : Matrix (Fin n) (Fin n) D.what₂.LL) (h : LocBasis D w Q e γ) :
    localization₂ (D.plEq w).asIdeal Q.L =
      localization₂ (D.plEq w).asIdeal (latOf (K := D.what₂.LL) fun a : Fin n => ∑ i, γ i a • Q.b (e.symm i)) := by sorry
