-- Prove2me | Theorems.hex_0b.hex_a6.Thm_GlobalTheory_Mem_ThModel_om_rational
-- name    : GlobalTheory.Mem.ThModel.om_rational
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:57:19.14048+00:00
-- url     : https://prove2.me/theorems/0ba642fb-7654-586b-8788-1bf64f3e4ceb
-- title:
--   Th Model: om rational
-- statement:
--   The Th Model construction uses the om rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SplitFacTwistRight.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SplitFacTwistRight.lean#L38-L46

import Mathlib
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankOrth
import Definitions.hex_60.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSignatureDecompositionDiagonal
import Definitions.hex_da.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrameBasisMatrixOrthogonalProperties
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_68.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitFacTwistRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ThModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Mem.ThModel.om_rational {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} {χ χ' : IdC D}
    {om : GA D V × GA D W →* Module.End ℂ (ThS ψ V W)} (h : IsWeilOn ψ V W χ χ' om)
    {γ : GA D V} (hγ : γ ∈ GQ V) {δ : GA D W} (hδ : δ ∈ GQ W) (Φ Φ' : ThS ψ V W) (w : WA V W)
    (e : Φ'.1 = Heisenberg₂ ψ V W w Φ.1) : (om (γ, δ) Φ).1 (actHom V W γ δ w) = Φ.1 w := by sorry
