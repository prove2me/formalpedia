-- Prove2me | Theorems.hex_44.hex_83.Thm_GlobalTheory_ConjTranslate_conj_fix
-- name    : GlobalTheory.ConjTranslate.conj_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:13:56.447552+00:00
-- url     : https://prove2.me/theorems/4483619b-bbb0-5d77-969f-a122a1bb09ac
-- title:
--   Conj Translate: conj fix
-- statement:
--   The Conj Translate construction uses the conj fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTorsionTranslateVacuumEntireGaussianGrowth.lean#L37-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTorsionTranslateVacuumEntireGaussianGrowth.lean#L37-L79

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_27.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateGaloisRationalityCmPoints
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisDataExists
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatible
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumNormConjCmPointsAllEmbeddings
import Definitions.hex_06.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTorsionTranslateVacuumEntireGaussianGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjTranslate
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ConjJet
open scoped BigOperators

theorem GlobalTheory.ConjTranslate.conj_fix (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (t0 : ℂ)
    (hc : Crv D cc δ) (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) (a d : ℕ) (L L')
    (h1 : SD D L) (h2 : SD D L') (hev : Even (a * d)) (G : VC D a d → ℂ)
    (hG : ThetaVectorUpToUnits D (tor0 D cc δ) t0 L L' G)
    (y : VC D a d) (hy : LaQ D (tor0 D cc δ) L L' y)
    (ρ : Qbar →ₐ[ℚ] ℂ) (hρ : FixK D Qbar ρ) :
    Differentiable ℂ (fnConj D Qbar ρ (U D (tor0 D cc δ) y G)) ∧
    fnConj D Qbar ρ (U D (tor0 D cc δ) y G) ≠ 0 ∧
    ∀ z, ‖fnConj D Qbar ρ (U D (tor0 D cc δ) y G) z‖ ^ 2 ≤ GlobalTheory.ColNorms.supConst D a d *
      normSq D (torConj D (tor0 D cc δ) Qbar ρ) (La D (torConj D (tor0 D cc δ) Qbar ρ) L L')
        (fnConj D Qbar ρ G) *
      Real.exp (Real.pi * (∑ τ, ∑ i, ∑ j, ‖z τ i j‖ ^ 2) / area (lamConj Qbar ρ (lamOf D cc δ))) := by sorry
