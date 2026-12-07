-- Prove2me | Theorems.hex_2b.hex_1c.Thm_GlobalTheory_Eis_ContModel_hypotheses_inhabited
-- name    : GlobalTheory.Eis.ContModel.hypotheses_inhabited
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:41:15.179865+00:00
-- url     : https://prove2.me/theorems/2b1ca920-61af-58e2-9e76-17c61d2bc6f1
-- title:
--   Cont Model: hypotheses inhabited
-- statement:
--   The Cont Model construction uses the hypotheses inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/ExistsNotEisContinues.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/ExistsNotEisContinues.lean#L17-L27

import Mathlib
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConstOneMemCuspFormsOfAnisotropic
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_62.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__ExistsNotEisContinues_c582e5c24844cc0f
import Theorems.hex_06.hex_91.Thm_GlobalTheory_Eis_DblModel_hypotheses_inhabited
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_55.hex_db.Thm_GlobalTheory_ThetaMean_Model_hypotheses_inhabited
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Filter Topology Set Metric MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.ContModel

theorem GlobalTheory.Eis.ContModel.hypotheses_inhabited (n b : ℕ) (s₁ : ℂ) :
    ∃ (D : D7) (V : HSp D) (a : GL (Fin V.rank) (AE D)) (μ : (AE D)ˣ →* Circle) (φ : GA D (dblSp V) → ℂ),
      V.rank = n ∧ IsMaj V a ∧ HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a) ∧ IsHeckeChar D μ ∧ ResEta D μ (2 * b) ∧
        φ ∈ degPS V a μ s₁ ∧ ∀ g, φ g ≠ 0 := by sorry
