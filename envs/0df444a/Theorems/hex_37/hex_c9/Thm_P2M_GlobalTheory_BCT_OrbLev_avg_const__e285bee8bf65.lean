-- Prove2me | Theorems.hex_37.hex_c9.Thm_P2M_GlobalTheory_BCT_OrbLev_avg_const__e285bee8bf65
-- name    : P2M_GlobalTheory_BCT_OrbLev_avg_const__e285bee8bf65
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:13:32.884667+00:00
-- url     : https://prove2.me/theorems/37c93fa3-3b1e-5bb4-adb1-897fb3339703
-- title:
--   P2 M Global Theory BCT Orb Lev avg const  e285bee8bf65: P2 M Global Theory BCT Orb Lev avg const  e285bee8bf65
-- statement:
--   The P2 M Global Theory BCT Orb Lev avg const  e285bee8bf65 construction uses the P2 M Global Theory BCT Orb Lev avg const  e285bee8bf65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralEqSumSmallerLevel.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralEqSumSmallerLevel.lean#L118-L121

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_ed.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliserStatement
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Definitions.hex_75.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.OrbLev
open Formalism.MainNotions.Gaps.CC.Fib MulAction Function
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
omit [TopologicalSpace G] [IsTopologicalGroup G]

theorem P2M_GlobalTheory_BCT_OrbLev_avg_const__e285bee8bf65 {H : Type} [Group H] (u : H → ℂ) (c : ℂ) (hu : ∀ h, u h = c) : avg u = c := by sorry

alias «GlobalTheory».«BCT».«OrbLev».«avg_const'» := P2M_GlobalTheory_BCT_OrbLev_avg_const__e285bee8bf65
