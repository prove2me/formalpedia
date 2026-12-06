-- Prove2me | Theorems.hex_11.hex_a8.Thm_UpperTheory_Gal_ClosedPhiFromClosedTrace_tieRep_holds
-- name    : UpperTheory.Gal.ClosedPhiFromClosedTrace.tieRep_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:25.845062+00:00
-- url     : https://prove2.me/theorems/11a8f809-303f-5e93-8325-7074b3525cb7
-- title:
--   Closed Phi From Closed Trace: tie Rep holds
-- statement:
--   The Closed Phi From Closed Trace construction uses the tie Rep holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/TieRep.lean#L64-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/TieRep.lean#L64-L127

import Mathlib
import Definitions.hex_8b.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IntBasisAlt
import Definitions.hex_e7.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IsOp2One
import Definitions.hex_8a.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_TieRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong GlobalTheory.WeilDeligne Matrix
open scoped Formalism.Per NNReal
open UpperTheory.Gal.ClosedPhiFromClosedTrace
noncomputable section
set_option maxHeartbeats 4000000

theorem UpperTheory.Gal.ClosedPhiFromClosedTrace.tieRep_holds :
    TrLin → CoordEx → CoordWD → ColInv → WeilPhi2 → TestTr → TieRep2 := by sorry
