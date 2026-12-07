-- Prove2me | Theorems.hex_1e.hex_eb.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_delta_eventually_one
-- name    : GlobalTheory.CompanionTheory.resultantFactorHypotheses.delta_eventually_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:02.617526+00:00
-- url     : https://prove2.me/theorems/1eeb9ab4-af6c-528f-94ec-3e0bb129f54a
-- title:
--   resultant Factor Hypotheses: delta eventually one
-- statement:
--   The resultant Factor Hypotheses construction uses the delta eventually one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/G2OfLocalOrbitCharacter.lean#L158-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/G2OfLocalOrbitCharacter.lean#L158-L214

import Mathlib
import Definitions.hex_04.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_GlobalComplexCoefficients
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLaplaceFactorisation
import Definitions.hex_d8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantFactorsProd
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_e9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportOfStTw2NeZero
import Definitions.hex_c7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G2OfLocalOrbitCharacter
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.resultantFactorHypotheses

theorem GlobalTheory.CompanionTheory.resultantFactorHypotheses.delta_eventually_one {E : Type} [Field E] [NumberField E] [IsCMField E] (μ : HChar E)
    (e : InfinitePlace E → ℤ) (hμ : IsMu μ e) (a b : ℕ) (P₁ P₂ : E[X])
    (h₁ : P₁ ∈ Ell E a) (h₂ : P₂ ∈ Ell E b) (hc : IsCoprime P₁ P₂) :
    ∀ᶠ w in (cofinite : Filter (Pl E)), GlobalTheory.BCT.delta w (μ.loc w) (atPl w P₁) (atPl w P₂) = 1 := by sorry
