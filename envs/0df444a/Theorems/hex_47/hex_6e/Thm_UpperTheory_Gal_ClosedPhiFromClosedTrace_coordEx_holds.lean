-- Prove2me | Theorems.hex_47.hex_6e.Thm_UpperTheory_Gal_ClosedPhiFromClosedTrace_coordEx_holds
-- name    : UpperTheory.Gal.ClosedPhiFromClosedTrace.coordEx_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:20.750937+00:00
-- url     : https://prove2.me/theorems/476e4ac4-09f4-5d73-af38-97e7a75477d9
-- title:
--   Closed Phi From Closed Trace: coord Ex holds
-- statement:
--   The Closed Phi From Closed Trace construction uses the coord Ex holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/CoordEx.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/CoordEx.lean#L21-L30

import Mathlib
import Definitions.hex_8b.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IntBasisAlt
import Definitions.hex_e0.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_CoordEx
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
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.Gal.ClosedPhiFromClosedTrace.coordEx_holds : CoordEx := by sorry
