-- Prove2me | Theorems.hex_47.hex_8b.Thm_GlobalTheory_ChainFr_Model_exists_vac
-- name    : GlobalTheory.ChainFr.Model.exists_vac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:21:22.30868+00:00
-- url     : https://prove2.me/theorems/478b4f0f-dd2e-51b6-a9fa-79afe2b173ef
-- title:
--   Model: exists vac
-- statement:
--   The Model construction uses the exists vac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/LowVanishFockOfLowVanish.lean#L78-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/LowVanishFockOfLowVanish.lean#L78-L92

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.Size GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.ChainFr GlobalTheory.ChainFr.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.ChainFr.Model.exists_vac {V W : HSp D} (A : Fr V) (B : Fr W) {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
    (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) :
    ∃ f, f ≠ 0 ∧ IsVacF ψ θ A B f ∧ ptF ψ θ A B f 1 = f ∧
      ∃ U : AddSubgroup (WO V W), IsOpen (U : Set (WO V W)) ∧ f ∈ fockSpan ψ θ A B U := by sorry
