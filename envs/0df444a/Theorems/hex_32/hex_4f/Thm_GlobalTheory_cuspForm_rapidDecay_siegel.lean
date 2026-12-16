-- Prove2me | Theorems.hex_32.hex_4f.Thm_GlobalTheory_cuspForm_rapidDecay_siegel
-- name    : GlobalTheory.cuspForm_rapidDecay_siegel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:57:04.128204+00:00
-- url     : https://prove2.me/theorems/324f275e-bde0-5c6b-9879-83114fac01b7
-- title:
--   Global Theory: cusp Form rapid Decay siegel
-- statement:
--   The Global Theory construction uses the cusp Form rapid Decay siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormRapidDecaySiegelConeRealPoints.lean#L13-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormRapidDecaySiegelConeRealPoints.lean#L13-L66

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_28.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightMulLeOfIsCompactStatement
import Definitions.hex_4c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightPositiveDiagonalLeSumAddInvStatement
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGLIteratedDecayModerateGrowthStatement
import Definitions.hex_f7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RapidDecaySmallestRatioAbsorbsHeightAndCharacterStatement
import Definitions.hex_d2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLUniformModerateGrowthStatement
import Definitions.hex_f1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRapidDecaySiegelConeRealPoints
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory

theorem GlobalTheory.cuspForm_rapidDecay_siegel : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ψ : Sm E a), IsCuspForm ψ → ∀ (Ω : Set (GL (Fin a) (Cinf E))), IsCompact Ω → ∀ t : ℝ, 0 < t → ∀ lam : Fin a → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Fin a → ℝ) (d : GL (Fin a) (Cinf E)), (∀ i, 0 < r i) → (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) → d.val = Matrix.diagonal (fun i => fun _ => (r i : ℂ)) → ∏ i, r i = 1 → ∀ c ∈ Ω, ‖ψ.1 (infGL E a (d * c))‖ ≤ C * ∏ i, r i ^ lam i := by sorry
