-- Prove2me | Theorems.hex_0b.hex_f8.Thm_GlobalTheory_T_smul_mem_hermitianLatticeAdelicCompletion_of_smul_le
-- name    : GlobalTheory.T.smul_mem_hermitianLatticeAdelicCompletion_of_smul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:07:57.568621+00:00
-- url     : https://prove2.me/theorems/0bf82eba-2ca1-5b9c-b6ba-c1c782aa2628
-- title:
--   T: smul mem hermitian Lattice Adelic Completion of smul le
-- statement:
--   The T construction uses the smul mem hermitian Lattice Adelic Completion of smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmulMemHermitianLatticeAdelicCompletionOfSmulLeStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmulMemHermitianLatticeAdelicCompletionOfSmulLeStatement.lean#L13-L14

import Mathlib
import Definitions.hex_c5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemHermitianLatticeAdelicCompletionOfSmulLe
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_12.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemHermitianLatticeAdelicCompletionOfSmulLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smul_mem_hermitianLatticeAdelicCompletion_of_smul_le : ∀ (D : D7) {k : ℕ} (L L' : Lt D.host.E k) (c : D.host.E), (∀ x ∈ L, c • x ∈ L') → ∀ u ∈ hatV L, ((1 : Af D.host.F) ⊗ₜ[D.host.F] c) • u ∈ hatV L' := by sorry
