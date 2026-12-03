-- Prove2me | Theorems.hex_3c.hex_e8.Thm_Formalism_L2_SG_Pf_AtPt_fact2
-- name    : Formalism.L2.SG.Pf.AtPt.fact2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:24:16.62866+00:00
-- url     : https://prove2.me/theorems/3ce84008-4308-574d-b3a5-61b53827f6c7
-- title:
--   At Pt: fact2
-- statement:
--   The At Pt construction uses the fact2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L656-L662
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L656-L662

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type*} [Field K] {n : ℕ}

theorem Formalism.L2.SG.Pf.AtPt.fact2 (S L W B : Matrix (Fin n) (Fin n) K) (hS : S * S = 1) (hSt : S.transpose = S)
    (hWt : W.transpose = W) :
    (L * W * B * S).transpose * S = (S * B.transpose * S) * (S * W * S) * (S * L.transpose * S) := by sorry
