-- Prove2me | Theorems.hex_15.hex_9f.Thm_P2M_GlobalTheory_CosLatHalf_smul_mem_latO_of_mem_hatMx__8433b49b7f01
-- name    : P2M_GlobalTheory_CosLatHalf_smul_mem_latO_of_mem_hatMx__8433b49b7f01
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:13:48.151472+00:00
-- url     : https://prove2.me/theorems/159f37d9-8c6d-5993-8e5b-dc18d0022265
-- title:
--   P2 M Global Theory Cos Lat Half smul mem lat O of mem hat Mx  8433b49b7f01: P2 M Global Theory Cos Lat Half smul mem lat O of mem hat Mx  8433b49b7f01
-- statement:
--   The P2 M Global Theory Cos Lat Half smul mem lat O of mem hat Mx  8433b49b7f01 construction uses the P2 M Global Theory Cos Lat Half smul mem lat O of mem hat Mx  8433b49b7f01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemCompletedHomLatticeOfMemLatticeHomCoset.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemCompletedHomLatticeOfMemLatticeHomCoset.lean#L18-L44

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedGridArrowLatticeIffIntegralFrameMatr
import Definitions.hex_57.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HostIdealUnitAtPlacesPrimeToLevel
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_2d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeOfMemLatticeHomCoset
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CosLatHalf
open GlobalTheory.RowLatChi Formalism.L2.DIV GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun

theorem P2M_GlobalTheory_CosLatHalf_smul_mem_latO_of_mem_hatMx__8433b49b7f01 {D : D7} {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} (hS : IsSelfDualC S ΛS) {e : AE D}
    {P : Finset (Formalism.L2.DIV.Pl D.host.E)} (he : IsIdemSum e P)
    (hAA : ∀ w ∈ P, ∃ a ∈ D.host.AA, Valued.v ((algebraMap D.host.E (Kw w)) a) = 1) {u : WO S T}
    (hm : u ∈ hatMx (homLat ΛS ΛT)) : e • u ∈ latO S T (ΛS : Set _) (ΛT : Set _) fun _ => True := by sorry

alias «GlobalTheory».«CosLatHalf».«smul_mem_latO_of_mem_hatMx'» := P2M_GlobalTheory_CosLatHalf_smul_mem_latO_of_mem_hatMx__8433b49b7f01
