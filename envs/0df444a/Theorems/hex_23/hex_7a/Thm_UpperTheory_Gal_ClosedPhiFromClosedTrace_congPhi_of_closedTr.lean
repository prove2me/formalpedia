-- Prove2me | Theorems.hex_23.hex_7a.Thm_UpperTheory_Gal_ClosedPhiFromClosedTrace_congPhi_of_closedTr
-- name    : UpperTheory.Gal.ClosedPhiFromClosedTrace.congPhi_of_closedTr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:41:51.415021+00:00
-- url     : https://prove2.me/theorems/237a5e2b-008e-52fc-9b23-db2493d0f436
-- title:
--   Closed Phi From Closed Trace: cong Phi of closed Tr
-- statement:
--   The Closed Phi From Closed Trace construction uses the cong Phi of closed Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/ClosedPhiOfClosedTr.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/ClosedPhiOfClosedTr.lean#L72-L81

import Mathlib
import Definitions.hex_e7.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IsOp2One
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClosedAtL
import Definitions.hex_54.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSstAtOfIsCrysAt
import Definitions.hex_c2.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_ClosedPhiOfClosedTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong GlobalTheory.WeilDeligne Matrix
open scoped Formalism.Per NNReal
open UpperTheory UpperTheory.Gal UpperTheory.Gal.ClosedPhiFromClosedTrace

theorem UpperTheory.Gal.ClosedPhiFromClosedTrace.congPhi_of_closedTr (H : ClosedTr) (hp : PowTr) : GlobalTheory.CongPhi.ClosedPhi := by sorry
