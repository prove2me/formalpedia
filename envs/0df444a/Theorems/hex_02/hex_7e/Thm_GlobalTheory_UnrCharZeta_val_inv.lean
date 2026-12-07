-- Prove2me | Theorems.hex_02.hex_7e.Thm_GlobalTheory_UnrCharZeta_val_inv
-- name    : GlobalTheory.UnrCharZeta.val_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:44:18.6788+00:00
-- url     : https://prove2.me/theorems/027e480c-6f93-587c-a0cb-4d23ee580e94
-- title:
--   Unr Char Zeta: val inv
-- statement:
--   The Unr Char Zeta construction uses the val inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdEulerFactorOfRamified.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdEulerFactorOfRamified.lean#L50-L51

import Mathlib
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsParamVecOne
import Definitions.hex_61.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedDoublingIntegralSplitPlaceAdelic
import Definitions.hex_d4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedDoublingIntegralInertAdelic
import Definitions.hex_04.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalParameterBoundNonsplitPlaces
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingIntegralInertPlace
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_fb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEulerFactorOfRamified
import Theorems.hex_47.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_inv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_inv


set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open Formalism.IndefR.Links (ChrEq)
noncomputable section
open GlobalTheory GlobalTheory.UnrCharZeta
open GlobalTheory.LFun GlobalTheory.PRep GlobalTheory.Core.Rk.TrivCoef
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open Formalism.L2.Host (HChar aboveF)
open GlobalTheory.CMVal (eulerFactor IsHeckeL)
variable {D : D7}
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.UnrCharZeta.val_inv (ν : HChar E) (w : HeightOneSpectrum (𝓞 E)) : (ν⁻¹).val w = (ν.val w)⁻¹ := by sorry
