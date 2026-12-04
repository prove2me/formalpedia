-- Prove2me | Theorems.hex_31.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_int_real
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockF_int_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:00:30.251034+00:00
-- url     : https://prove2.me/theorems/31b83daf-1365-5720-9f68-846c5149a81f
-- title:
--   Trace Integrality: fock F int real
-- statement:
--   The Trace Integrality construction uses the fock F int real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColInf.lean#L108-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColInf.lean#L108-L115

import Mathlib
import Definitions.hex_88.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColFin
import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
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
open Formalism.REAL (fockF)
variable {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockF_int_real {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∃ r : ℝ, fockF (MvPolynomial.map (Int.castRingHom ℂ) p) (MvPolynomial.map (Int.castRingHom ℂ) q) = (r : ℂ) := by sorry
