-- Prove2me | Theorems.hex_39.hex_45.Thm_GlobalTheory_GLFin_Inhab_contDiffOn_invL
-- name    : GlobalTheory.GLFin.Inhab.contDiffOn_invL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:42:45.132873+00:00
-- url     : https://prove2.me/theorems/39455b7a-c363-5802-8039-135312f53ca1
-- title:
--   Inhab: cont Diff On inv L
-- statement:
--   The Inhab construction uses the cont Diff On inv L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDirac.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDirac.lean#L18-L28

import Mathlib
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantApproxIdentityRealLieSmoothin
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_1c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDirac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutGrowth.ApproxId GlobalTheory.GLFin
open scoped ContDiff
open GlobalTheory GlobalTheory.GLFin GlobalTheory.GLFin.Inhab
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
omit [IsTotallyComplex E]

theorem GlobalTheory.GLFin.Inhab.contDiffOn_invL : ContDiffOn ℝ ∞ (fun x : Lie E a => toL (Matrix.of x)⁻¹) (invSet E a) := by sorry
