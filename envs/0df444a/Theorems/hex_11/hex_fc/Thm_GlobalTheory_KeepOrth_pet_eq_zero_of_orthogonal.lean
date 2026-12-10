-- Prove2me | Theorems.hex_11.hex_fc.Thm_GlobalTheory_KeepOrth_pet_eq_zero_of_orthogonal
-- name    : GlobalTheory.KeepOrth.pet_eq_zero_of_orthogonal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T21:04:35.489759+00:00
-- url     : https://prove2.me/theorems/11fc30ae-bf75-5d8a-bd56-a86d505b5a27
-- title:
--   Keep Orth: pet eq zero of orthogonal
-- statement:
--   The Keep Orth construction uses the pet eq zero of orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfOrthogonal.lean#L318-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PetEqZeroOfOrthogonal.lean#L318-L362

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
variable {ω : HChar E} (μ : Measure (GA E a)) [μ.IsHaarMeasure] {ψ : GA E a → ℂ}
variable {V : Submodule ℂ (Sm E a)}

theorem GlobalTheory.KeepOrth.pet_eq_zero_of_orthogonal (hB : GlobalTheory.Published.CuspFormsBoundedGL) (E : Type) [Field E] [NumberField E]
    [IsTotallyComplex E] (a : ℕ) (π π' : CuspSub E a) (ω : HChar E) (hω : ω.IsUnitary) (h : π.HasCentChar ω)
    (h' : π'.HasCentChar ω) (μ : Measure (GA E a)) [μ.IsHaarMeasure]
    (h0 : ∀ φ ∈ π.V, ∀ ψ ∈ π'.V, pet (latticeGL E a) μ φ.1 ψ.1 = 0) :
    (∀ φ ∈ π.V, ∀ ψ ∈ π'.V, ∀ y : GL (Fin a) (Cinf E),
      pet (latticeGL E a) μ (fun g => φ.1 (g * infGL E a y)) ψ.1 = 0) ∧
    ∀ F ∈ withSmoothings π, ∀ F' ∈ withSmoothings π', pet (latticeGL E a) μ F.1 F'.1 = 0 := by sorry
