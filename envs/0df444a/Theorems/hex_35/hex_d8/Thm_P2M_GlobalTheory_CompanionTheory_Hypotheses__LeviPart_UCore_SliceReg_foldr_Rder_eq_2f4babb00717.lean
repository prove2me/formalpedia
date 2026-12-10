-- Prove2me | Theorems.hex_35.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_SliceReg_foldr_Rder_eq_2f4babb00717
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_SliceReg_foldr_Rder_eq_2f4babb00717
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:35:46.035436+00:00
-- url     : https://prove2.me/theorems/35d82fe4-cbf2-5a45-9ab7-5e042a9624cf
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Reg foldr Rder eq 2f4babb00717: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Reg foldr Rder eq 2f4babb007
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Reg foldr Rder eq 2f4babb00717 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Reg foldr Rder eq 2f4babb00717 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothAutomorphicDerivativeGrowth.lean#L90-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothAutomorphicDerivativeGrowth.lean#L90-L106

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_da.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbRelAtRealPlaceOfUnitaryEmbedding
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionSmoothBounded
import Definitions.hex_fd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixExpSmulMulEqMulExpSmulOfIntertwine
import Definitions.hex_bf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NcardRationalPointsTranslatedCompactLePow
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c6.hex_47.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormInfLeOfEntries
import Definitions.hex_8e.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothAutomorphicDerivativeGrowth
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_73.hex_20.Thm_GlobalTheory_SmoothForms_foldr_Rder_eq
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.SliceReg
variable {D : D7}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_SliceReg_foldr_Rder_eq_2f4babb00717 {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (hθ : IsInfFam θ) {V V' : HSp D}
    {ι : V'.V →ₗ[D.host.E] V.V} (hι : HSpace.IsIsomEmb V' V ι) {s : GA D V' →* GA D V} (hs : ∀ h, EmbRel V V' ι (s h) h)
    {y : GA D V} (hy : ∀ h, s h * y = y * s h) (ψ : GA D V → ℂ)
    (l : List (D.what₂.Tau × Matrix (Fin V'.rank) (Fin V'.rank) ℂ)) (hl : ∀ p ∈ l, p.2 ∈ lieAt V' p.1) :
    ∃ l' : List (ℝ → GA D V), (∀ γ ∈ l', IsRealLine D.sp.cm.sig V.gram γ) ∧
      ∀ h, (l.foldr (fun p f => Rder θ V' p.1 p.2 f) (fun h => ψ (s h * y))) h = l'.foldr lineDer ψ (s h * y) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«SliceReg».«foldr_Rder_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_SliceReg_foldr_Rder_eq_2f4babb00717
