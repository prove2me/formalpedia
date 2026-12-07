-- Prove2me | Theorems.hex_0c.hex_7f.Thm_GlobalTheory_SWLink_Darb_coEquiv_rat
-- name    : GlobalTheory.SWLink.Darb.coEquiv_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:16.012666+00:00
-- url     : https://prove2.me/theorems/0c7f4442-4b16-55b9-87e7-95657191fa18
-- title:
--   Darb: co Equiv rat
-- statement:
--   The Darb construction uses the co Equiv rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxBasisAdaptedCoordinates.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxBasisAdaptedCoordinates.lean#L153-L162

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxBasisAdaptedCoordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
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
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.Darb
variable {D : D7} {m n d : ℕ}

theorem GlobalTheory.SWLink.Darb.coEquiv_rat (V : HSp D) (T : GL (Fin (n + n)) D.host.E) (ε : Module.Basis (Fin d) D.host.F D.host.E)
    (u : Matrix (Fin V.rank) (Fin (n + n)) D.host.E) : ∃ y z : Fin V.rank × Fin n × Fin d → D.host.F,
    coEquiv V T ε (rat u) =
      (fun i => algebraMap D.host.F (AF D.host.F) (y i), fun i => algebraMap D.host.F (AF D.host.F) (z i)) := by sorry
