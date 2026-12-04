-- Prove2me | Theorems.hex_38.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BadPrimesPeriodBound_T_mem_badS
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound.T_mem_badS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:06.194363+00:00
-- url     : https://prove2.me/theorems/388032df-4ada-504f-9307-36f2da07f630
-- title:
--   Bad Primes Period Bound: T mem bad S
-- statement:
--   The Bad Primes Period Bound construction uses the T mem bad S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/BadPrimesPeriodBound.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/BadPrimesPeriodBound.lean#L48-L48

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker

theorem GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound.T_mem_badS (D : D7) (u : D.what₂.Word) : (D.mem u).A.T ∈ badS D := by sorry
