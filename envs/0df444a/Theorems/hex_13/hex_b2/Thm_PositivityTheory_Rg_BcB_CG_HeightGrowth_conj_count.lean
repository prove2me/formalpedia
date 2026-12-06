-- Prove2me | Theorems.hex_13.hex_b2.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_conj_count
-- name    : PositivityTheory.Rg.BcB.CG.HeightGrowth.conj_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:53:21.798831+00:00
-- url     : https://prove2.me/theorems/13b24953-103d-541c-bb1e-69b1ec355daa
-- title:
--   Height Growth: conj count
-- statement:
--   The Height Growth construction uses the conj count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PGrowth.lean#L366-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PGrowth.lean#L366-L452

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_dd.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PGrowth
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.HeightGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open PositivityTheory.Rg.BcB.E
open scoped ENNReal Pointwise
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH

theorem PositivityTheory.Rg.BcB.CG.HeightGrowth.conj_count (hS : SizeBasic) {a b : ℕ} (Q : Set (H E a b)) (hQ : IsCompact Q) :
    ∃ n₀ k₀ : ℝ, 0 ≤ n₀ ∧ 0 ≤ k₀ ∧ ∀ x : H E a b,
      ∑' δ : ratH E a b, Q.indicator (1 : H E a b → ℝ≥0∞) (x⁻¹ * (δ : H E a b) * x) ≤
        ENNReal.ofReal (n₀ * Real.exp (k₀ * (logSize x.1 + logSize x.2))) := by sorry
