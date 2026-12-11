-- Prove2me | Theorems.hex_2c.hex_12.Thm_GlobalTheory_CosetOrth_fe_incA_mul
-- name    : GlobalTheory.CosetOrth.fe_incA_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T06:32:11.594747+00:00
-- url     : https://prove2.me/theorems/2c122579-34a8-5f91-8b30-a32f880bc4f2
-- title:
--   Coset Orth: fe inc A mul
-- statement:
--   The Coset Orth construction uses the fe inc A mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralOfCompletedLatticeSelfDualRankOne.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralOfCompletedLatticeSelfDualRankOne.lean#L46-L47

import Mathlib
import Definitions.hex_6f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IpEqZeroOfHeisEigen
import Definitions.hex_48.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterFiniteIdeleValueEq
import Definitions.hex_09.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfCompletedLatticeSelfDualRankOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
open scoped nonZeroDivisors
open GlobalTheory.CosetOrth
noncomputable section
open GlobalTheory GlobalTheory.CosetOrth
variable {D : D7}

theorem GlobalTheory.CosetOrth.fe_incA_mul (a : D.host.E) (z : AE D) : fe D (incA D a * z) = algebraMap D.host.E (FA D) a * fe D z := by sorry
