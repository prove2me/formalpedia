-- Prove2me | Theorems.hex_35.hex_96.Thm_GlobalTheory_LocLanglands_precedes_of_segDual_precedes
-- name    : GlobalTheory.LocLanglands.precedes_of_segDual_precedes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:38:53.780623+00:00
-- url     : https://prove2.me/theorems/3596cf33-3dde-5f50-b9c5-2d965a6f0188
-- title:
--   Loc Langlands: precedes of seg Dual precedes
-- statement:
--   The Loc Langlands construction uses the precedes of seg Dual precedes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrecedesOfSegDualPrecedes.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrecedesOfSegDualPrecedes.lean#L14-L33

import Mathlib
import Definitions.hex_45.hex_c7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsDataDualGL_f447bb131475bfa6
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_ee.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlace
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_e0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrecedesOfSegDualPrecedes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult
open GlobalTheory GlobalTheory.LocLanglands

theorem GlobalTheory.LocLanglands.precedes_of_segDual_precedes :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    ∀ D : IrrGL k → IrrGL k, (∀ x y, DualCl x y ↔ y = D x) → (∀ x, D (D x) = x) →
      (∀ (x : IrrGL k) (s : ℂ), D (x.nu s) = (D x).nu (-s)) → (∀ x, x.IsCusp → (D x).IsCusp) →
      (∀ x, (D x).1 = x.1) → ∀ Δ Γ Δ' Γ' : Segment k, SegDual Δ Δ' → SegDual Γ Γ' → Γ'.Precedes Δ' → Δ.Precedes Γ := by sorry
