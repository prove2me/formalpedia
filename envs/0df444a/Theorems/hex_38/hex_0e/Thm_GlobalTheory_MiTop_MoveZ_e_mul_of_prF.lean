-- Prove2me | Theorems.hex_38.hex_0e.Thm_GlobalTheory_MiTop_MoveZ_e_mul_of_prF
-- name    : GlobalTheory.MiTop.MoveZ.e_mul_of_prF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:31:27.116926+00:00
-- url     : https://prove2.me/theorems/380edb0c-d832-53a3-80bd-8e32f3897ccb
-- title:
--   Move Z: e mul of pr F
-- statement:
--   The Move Z construction uses the e mul of pr F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BaseMovesVectorZ.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BaseMovesVectorZ.lean#L167-L172

import Mathlib
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Placed
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_d9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRedIffIsPat
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LamEqOfRed
import Definitions.hex_c1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacedBesselTranslateVector
import Definitions.hex_80.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlacesMul
import Definitions.hex_dc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelZeroUniformizerFrameUnipotentAndEmbedGL
import Definitions.hex_04.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FunctionalValuesIntegralVectorsOfIntegerVectors
import Definitions.hex_0b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseMovesVectorZ
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.LocMod Matrix
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.MoveZ
variable {D : D7} {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k']

theorem GlobalTheory.MiTop.MoveZ.e_mul_of_prF (q : SplitPt D k) {PP : Formalism.L2.DIV.Pl D.host.E} (he : Formalism.L2.NTheta.IsIdemAt q.e PP)
    (x y : Formalism.IndefR.Datum.EAf D) (s : k) (h : q.prF he x = s * q.prF he y) : toEAf D q.e * x = toEAf D (q.sec s) * y := by sorry
