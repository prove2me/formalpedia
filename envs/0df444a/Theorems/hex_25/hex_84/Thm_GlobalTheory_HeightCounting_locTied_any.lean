-- Prove2me | Theorems.hex_25.hex_84.Thm_GlobalTheory_HeightCounting_locTied_any
-- name    : GlobalTheory.HeightCounting.locTied_any
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:32.058487+00:00
-- url     : https://prove2.me/theorems/25849465-a31f-56c2-9029-f60d7dd8370e
-- title:
--   Height Counting: loc Tied any
-- statement:
--   The Height Counting construction uses the loc Tied any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NTiedLocTiedOfBuilt.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NTiedLocTiedOfBuilt.lean#L12-L14

import Mathlib
import Definitions.hex_dd.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyAllIff
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEqOneOfVEqZero
import Definitions.hex_b5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NTiedLocTiedOfBuilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.HeightCounting

theorem GlobalTheory.HeightCounting.locTied_any (D' : D7) : Nonempty (Formalism.L2.LocTied D') := by sorry
