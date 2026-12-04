-- Prove2me | solution 1 for GlobalTheory.SlopeRec.le_maxLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:42:02.103952+00:00
-- url     : https://prove2.me/submissions/c355457a-b1b9-464a-a2e0-d0911edefd90

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AMiEqAMinusQ
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
namespace GlobalTheory.SlopeRec
theorem _root_.solution {D : D7} (g : ℕ → ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) : g j ≤ maxLift D g :=
  le_sup' g (mem_Icc.2 ⟨h1, h2⟩)
end GlobalTheory.SlopeRec
