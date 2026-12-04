-- Prove2me | Theorems.hex_0a.hex_dc.Thm_GlobalTheory_ChainFr_Model_fockS_offdiag
-- name    : GlobalTheory.ChainFr.Model.fockS_offdiag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:22:01.800462+00:00
-- url     : https://prove2.me/theorems/0adce856-16ab-5736-9d58-21aea0e3197a
-- title:
--   Model: fock S offdiag
-- statement:
--   The Model construction uses the fock S offdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/LowVanishFockOfLowVanish.lean#L128-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/LowVanishFockOfLowVanish.lean#L128-L132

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

theorem GlobalTheory.ChainFr.Model.fockS_offdiag (τ : D.what₂.Tau) :
    fockS τ ![true, false] ![true] (Matrix.single 0 1 1) (1 : PolF D 1 2) =
      -(MvPolynomial.X (τ, 0, 0) * MvPolynomial.X (τ, 0, 1)) ∧
    fockS τ ![true, false] ![true] (Matrix.single 1 0 1) (1 : PolF D 1 2) = 0 := by sorry
