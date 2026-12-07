-- Prove2me | Theorems.hex_19.hex_a5.Thm_GlobalTheory_SWLink_Conj_cjG_val
-- name    : GlobalTheory.SWLink.Conj.cjG_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:40:42.668877+00:00
-- url     : https://prove2.me/theorems/19a56f3c-a438-596d-8ce5-3f42c00c9ff3
-- title:
--   Conj: cj G val
-- statement:
--   The Conj construction uses the cj G val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryGroupConjHermitianAutomorphisms.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryGroupConjHermitianAutomorphisms.lean#L22-L22

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_87.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupConjHermitianAutomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
noncomputable section
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.Conj
variable {D : D7}

theorem GlobalTheory.SWLink.Conj.cjG_val {k : ℕ} (g : GL (Fin k) (AE D)) : (cjG D k g).1 = cj g.1 := by sorry
