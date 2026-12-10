-- Prove2me | Theorems.hex_2c.hex_2f.Thm_GlobalTheory_KeepOrth_analyticOnNhd_along
-- name    : GlobalTheory.KeepOrth.analyticOnNhd_along
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T21:03:41.814021+00:00
-- url     : https://prove2.me/theorems/2c2f7e5b-4195-55dc-aa49-0fd4ecefe277
-- title:
--   Keep Orth: analytic On Nhd along
-- statement:
--   The Keep Orth construction uses the analytic On Nhd along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfOrthogonal.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfOrthogonal.lean#L81-L93

import Mathlib
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_62.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinit
import Definitions.hex_cd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplacianPolynomialKernelOfPolynomialLaplacian
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
import Definitions.hex_a3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLImageBallMemNhds
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_bf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PetEqZeroOfOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Petersson Formalism.L2.Host
open Filter Topology GlobalTheory.HCAlpha GlobalTheory.ExpDeriv
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.KeepOrth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.KeepOrth.analyticOnNhd_along {F : Sm E a} {p : Polynomial ℂ} (hp : p ≠ 0) (hF : Polynomial.aeval (lapOp E a) p F = 0)
    (x : GA E a) (X : Lie E a) : AnalyticOnNhd ℝ (fun t : ℝ => F.1 (x * infGL E a (expGL X t))) Set.univ := by sorry
