-- Prove2me | Theorems.hex_25.hex_cb.Thm_GlobalTheory_KeepOrth_exists_poly_central
-- name    : GlobalTheory.KeepOrth.exists_poly_central
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T21:07:26.615523+00:00
-- url     : https://prove2.me/theorems/25cbb6d5-ce9d-5f7e-854b-a9c28ec4eec9
-- title:
--   Keep Orth: exists poly central
-- statement:
--   The Keep Orth construction uses the exists poly central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfOrthogonal.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfOrthogonal.lean#L20-L31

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

theorem GlobalTheory.KeepOrth.exists_poly_central {f : Sm E a} (h : IsAutForm f) {z : Module.End ℂ (Sm E a)} (hz : z ∈ Zalg E a) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ Polynomial.aeval z p f = 0 := by sorry
