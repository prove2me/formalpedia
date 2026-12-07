-- Prove2me | Theorems.hex_03.hex_f8.Thm_GlobalTheory_Eis_ContModel_eisCont_right
-- name    : GlobalTheory.Eis.ContModel.eisCont_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:26.295509+00:00
-- url     : https://prove2.me/theorems/03f8e632-25a9-5bf9-8c69-d71408f1c1f9
-- title:
--   Cont Model: eis Cont right
-- statement:
--   The Cont Model construction uses the eis Cont right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/ExistsNotEisContinues.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/ExistsNotEisContinues.lean#L36-L46

import Mathlib
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConstOneMemCuspFormsOfAnisotropic
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_62.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__ExistsNotEisContinues_c582e5c24844cc0f
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat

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
variable {D : D7} {V : HSp D} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle} {s₁ : ℂ} {φ : GA D (dblSp V) → ℂ}

theorem GlobalTheory.Eis.ContModel.eisCont_right (ha : IsMaj V a) (hμ : IsHeckeChar D μ) (hφ : φ ∈ degPS V a μ s₁) :
    (∀ s ∈ rightOf (V.rank / 2), eisCont V (flat V a φ s₁) s = eis V (flat V a φ s₁ s)) ∧
    (∀ g, DifferentiableOn ℂ (eisCont V (flat V a φ s₁) · g) (rightOf (V.rank / 2))) ∧
    ContinuousOn (fun x : ℂ × GA D (dblSp V) => eisCont V (flat V a φ s₁) x.1 x.2) (rightOf (V.rank / 2) ×ˢ univ) := by sorry
