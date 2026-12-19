-- Prove2me | Theorems.hex_2f.hex_46.Thm_GlobalTheory_TwV_modelsOK_of_joints
-- name    : GlobalTheory.TwV.modelsOK_of_joints
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:17:34.9724+00:00
-- url     : https://prove2.me/theorems/2f46e330-c028-5cef-9b2e-753964600d47
-- title:
--   Tw V: models OK of joints
-- statement:
--   The Tw V construction uses the models OK of joints property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaLocalModelsOfSplitUnramifiedJoints.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaLocalModelsOfSplitUnramifiedJoints.lean#L11-L28

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointSiteChainComparedCarriesAdmittedSystemStatement
import Definitions.hex_c0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLocalModelsOfSplitUnramifiedJoints
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
open GlobalTheory GlobalTheory.TwV

theorem GlobalTheory.TwV.modelsOK_of_joints : Lt.AdmAtEnt2 → Lt.CurveEx → ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Dx : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Dx cX} (t : KerEntTied ex), (∀ μ, DV.Used D μ → JointsAt t μ) → (∀ u, ex.tw.e0 u D.what₂.mu0 = ex.tw.eMu0 u 0 (Nat.zero_le _)) → OrbitPlaces.Stab0 D → 2 * rG L.sc ≤ D.R.k → GlobalTheory.TwU.ModelsOK D Gl ex.cmp Dx ex.tw := by sorry
