-- Prove2me | Theorems.hex_3e.hex_69.Thm_GlobalTheory_Orb_exists_map_infFinEquiv_eq_prod
-- name    : GlobalTheory.Orb.exists_map_infFinEquiv_eq_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:13:57.747354+00:00
-- url     : https://prove2.me/theorems/3e69f0e5-e54e-525d-8738-9a11c46ff8e7
-- title:
--   Orb: exists map inf Fin Equiv eq prod
-- statement:
--   The Orb construction uses the exists map inf Fin Equiv eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L238-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L238-L246

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}

theorem GlobalTheory.Orb.exists_map_infFinEquiv_eq_prod (μ : Measure (GAd σ J)) [μ.IsHaarMeasure] :
    ∃ (μa : Measure (GInf σ J)) (μf : Measure (GFin σ J)), μa.IsHaarMeasure ∧ μf.IsHaarMeasure ∧
      μ.map (infFinEquiv σ J) = μa.prod μf := by sorry
