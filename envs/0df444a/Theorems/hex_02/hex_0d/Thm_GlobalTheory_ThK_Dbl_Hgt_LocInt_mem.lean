-- Prove2me | Theorems.hex_02.hex_0d.Thm_GlobalTheory_ThK_Dbl_Hgt_LocInt_mem
-- name    : GlobalTheory.ThK.Dbl.Hgt.LocInt.mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:11:35.526243+00:00
-- url     : https://prove2.me/theorems/020db629-39d9-5be7-9a0d-b0d35f7a6b9d
-- title:
--   Loc Int: mem
-- statement:
--   The Loc Int construction uses the mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtFin.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtFin.lean#L22-L25

import Mathlib
import Definitions.hex_13.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtWitt
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_d7.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_MemKFinOfFrameIntegral
import Definitions.hex_54.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasSatOfFamily
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_0c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtFin
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped Matrix TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
open PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
omit [NumberField E]

theorem GlobalTheory.ThK.Dbl.Hgt.LocInt.mem {z : E} (h : LocInt v z) : inclR (F := F) (Fv F v) z ∈ intLoc F E v := by sorry
