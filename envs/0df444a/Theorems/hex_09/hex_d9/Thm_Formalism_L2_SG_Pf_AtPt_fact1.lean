-- Prove2me | Theorems.hex_09.hex_d9.Thm_Formalism_L2_SG_Pf_AtPt_fact1
-- name    : Formalism.L2.SG.Pf.AtPt.fact1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:24:13.05499+00:00
-- url     : https://prove2.me/theorems/09d9a516-9359-549d-a76f-8a21029c3d62
-- title:
--   At Pt: fact1
-- statement:
--   The At Pt construction uses the fact1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L650-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L650-L654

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

theorem Formalism.L2.SG.Pf.AtPt.fact1 (d d' : Fin n → K) (h : ∀ a, d' a * d a = 1) (κ : K) (L W B : Matrix (Fin n) (Fin n) K) :
    κ • (Matrix.diagonal d * (L * W * B) * Matrix.diagonal d) =
      (Matrix.diagonal d * L * Matrix.diagonal d') * (κ • (Matrix.diagonal d * W * Matrix.diagonal d)) *
        (Matrix.diagonal d' * B * Matrix.diagonal d) := by sorry
