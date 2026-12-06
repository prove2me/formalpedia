-- Prove2me | solution 1 for GlobalTheory.Adopt.archimedeanSumSizeBound_largeData_from_factors
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:24:21.090678+00:00
-- url     : https://prove2.me/submissions/961b91cf-7da1-4a17-bf1e-5a14a79ba96d

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryConjSplitSupportedFiniteAdelicPoi
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_20.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSq
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSumSizeBoundLargeDataFromFactors
import Theorems.hex_85.hex_5f.Thm_DeltaFormSums_GlobalTheory_CompanionTheory_InfAssembly_infAt_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace DeltaFormSums
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
noncomputable section
namespace GlobalTheory.CompanionTheory.InfAssembly
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG
theorem infK_of_factors : SumOKK → DepthK → InfScalK → InfTensK → InfCountK → InfClassK → InfTopK → InfRowK → InfPairK → InfPsiK →
    InfFormK → InfK := by
  rintro ⟨c0, h0⟩ ⟨c1, h1⟩ ⟨c2, h2⟩ ⟨c3, h3⟩ ⟨c4, h4⟩ ⟨c5, h5⟩ ⟨c6, h6⟩ ⟨c7, h7⟩ ⟨c8, h8⟩ ⟨c9, h9⟩ ⟨c10, h10⟩
  refine ⟨max c0 (max c1 (max c2 (max c3 (max c4 (max c5 (max c6 (max c7 (max c8 (max c9 (c10)))))))))), fun CF hCF => ?_⟩
  simp only [max_le_iff] at hCF
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hCF
  obtain ⟨C1, h1⟩ := h1 CF a1
  obtain ⟨C2, h2⟩ := h2 CF a2
  obtain ⟨C3, h3⟩ := h3 CF a3
  obtain ⟨C4, h4⟩ := h4 CF a4
  obtain ⟨C5, h5⟩ := h5 CF a5
  obtain ⟨C6, h6⟩ := h6 CF a6
  obtain ⟨C7, h7⟩ := h7 CF a7
  obtain ⟨C8, h8⟩ := h8 CF a8
  obtain ⟨C9, h9⟩ := h9 CF a9
  obtain ⟨crystallineComparison, h10⟩ := h10 CF a10
  refine ⟨16 * max 0 (max C1 (max C2 (max C3 (max C4 (max C5 (max C6 (max C7 (max C8 (max C9 (crystallineComparison)))))))))), fun ε C hC => ?_⟩
  have hC' : max 0 (max C1 (max C2 (max C3 (max C4 (max C5 (max C6 (max C7 (max C8 (max C9 (crystallineComparison)))))))))) ≤ C / 16 := by linarith
  simp only [max_le_iff] at hC'
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hC'
  obtain ⟨x0, h0⟩ := h0 ε CF a0
  obtain ⟨x1, h1⟩ := h1 ε (C / 16) b1
  obtain ⟨x2, h2⟩ := h2 ε (C / 16) b2
  obtain ⟨x3, h3⟩ := h3 ε (C / 16) b3
  obtain ⟨x4, h4⟩ := h4 ε (C / 16) b4
  obtain ⟨x5, h5⟩ := h5 ε (C / 16) b5
  obtain ⟨x6, h6⟩ := h6 ε (C / 16) b6
  obtain ⟨x7, h7⟩ := h7 ε (C / 16) b7
  obtain ⟨x8, h8⟩ := h8 ε (C / 16) b8
  obtain ⟨x9, h9⟩ := h9 ε (C / 16) b9
  obtain ⟨x10, h10⟩ := h10 ε (C / 16) b10
  refine ⟨max x0 (max x1 (max x2 (max x3 (max x4 (max x5 (max x6 (max x7 (max x8 (max x9 (x10)))))))))), ?_⟩
  intro D large₂ hε hx Γ _ _ Pl0 T A Ks _ _ _ R F hSet ch hIs hAt hFd
  simp only [max_le_iff] at hx
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10⟩ := hx
  have hb : 1 ≤ large₂.sc.b := Real.one_le_exp (Real.rpow_nonneg (by linarith [large₂.sc.one_lt_alt]) _)
  have h := infAt_of ch F (C / 16) large₂.sc.b b0 hb (fun a => h0 D large₂ hε y0 Γ Pl0 T A Ks R F hSet ch hIs hAt _ a)
    (h1 D large₂ hε y1 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
    (h2 D large₂ hε y2 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
    (h3 D large₂ hε y3 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
    (h4 D large₂ hε y4 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
    (h5 D large₂ hε y5 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
    (h6 D large₂ hε y6 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
    (h7 D large₂ hε y7 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
    (h8 D large₂ hε y8 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
    (h9 D large₂ hε y9 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
    (h10 D large₂ hε y10 Γ Pl0 T A Ks R F hSet ch hIs hAt hFd)
  rwa [show 16 * (C / 16) = C by ring] at h
end GlobalTheory.CompanionTheory.InfAssembly
end
end
end DeltaFormSums
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
theorem solution : SumOKK → DepthK → InfScalK → InfTensK → InfCountK → InfClassK → InfTopK → InfRowK → InfPairK → InfPsiK → InfFormK → InfK := by
  first | exact @DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.infK_of_factors | exact DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.infK_of_factors | (intros; apply DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.infK_of_factors <;> assumption)
