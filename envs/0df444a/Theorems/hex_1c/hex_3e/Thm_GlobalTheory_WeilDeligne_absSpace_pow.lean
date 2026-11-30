-- Prove2me | Theorems.hex_1c.hex_3e.Thm_GlobalTheory_WeilDeligne_absSpace_pow
-- name    : GlobalTheory.WeilDeligne.absSpace_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:05:05.901186+00:00
-- url     : https://prove2.me/theorems/1c3ecfc0-961b-49f4-a7fa-bc22f9f38d35
-- title:
--   Weil Deligne: abs Space pow
-- statement:
--   The Weil Deligne construction uses the abs Space pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenspaceLeEigenspacePow.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenspaceLeEigenspacePow.lean#L22-L48

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_21.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowEqPowOfWeilDegreeEqSmoothStatement
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceLeEigenspacePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne

theorem GlobalTheory.WeilDeligne.absSpace_pow {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : End ℂ V} (hf : f.IsSemisimple) {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    absSpace (f ^ m) (r ^ m) = absSpace f r := by sorry
