-- Prove2me | Theorems.hex_15.hex_bd.Thm_P2M_GlobalTheory_ConeSmallMidJB_SwapShear_incV_single__8d128739f433
-- name    : P2M_GlobalTheory_ConeSmallMidJB_SwapShear_incV_single__8d128739f433
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:30:03.516379+00:00
-- url     : https://prove2.me/theorems/15bd94c8-7196-5b32-a3c2-b79db7182963
-- title:
--   P2 M Global Theory Cone Small Mid JB Swap Shear inc V single  8d128739f433: P2 M Global Theory Cone Small Mid JB Swap Shear inc V single  8d128739f433
-- statement:
--   The P2 M Global Theory Cone Small Mid JB Swap Shear inc V single  8d128739f433 construction uses the P2 M Global Theory Cone Small Mid JB Swap Shear inc V single  8d128739f433 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleSecond.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleSecond.lean#L41-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_8e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJB
open GlobalTheory.ConeSmallMidJB.SwapShear
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ConeSmallMidJB_SwapShear_incV_single__8d128739f433 {n : ℕ} (j : Fin n) : incV F (Pi.single j (1 : E)) = Pi.single j 1 := by sorry

alias «GlobalTheory».«ConeSmallMidJB».«SwapShear».«incV_single'» := P2M_GlobalTheory_ConeSmallMidJB_SwapShear_incV_single__8d128739f433
