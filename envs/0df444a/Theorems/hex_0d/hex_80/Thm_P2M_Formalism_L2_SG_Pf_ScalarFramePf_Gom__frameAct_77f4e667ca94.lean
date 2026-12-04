-- Prove2me | Theorems.hex_0d.hex_80.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__frameAct_77f4e667ca94
-- name    : P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__frameAct_77f4e667ca94
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:52:39.979904+00:00
-- url     : https://prove2.me/theorems/0d80a465-636c-5228-a382-5e9715ca2440
-- title:
--   P2 M Formalism L2 SG Pf Scalar Frame Pf Gom  frame Act 77f4e667ca94: P2 M Formalism L2 SG Pf Scalar Frame Pf Gom  frame Act 77f4e667ca94
-- statement:
--   The P2 M Formalism L2 SG Pf Scalar Frame Pf Gom  frame Act 77f4e667ca94 construction uses the P2 M Formalism L2 SG Pf Scalar Frame Pf Gom  frame Act 77f4e667ca94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfG.lean#L156-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfG.lean#L156-L174

import Mathlib
import Definitions.hex_ca.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfF
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_cd.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__frameAct_77f4e667ca94 (u h : Fin (D.R.rS + 1) → (VS D).V)
    (η : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E))
    (h1 : ∀ a b, b < a → η a b = 0) (h2 : ∀ a, η a a = 1) :
    Gom' u (frameAct h η) = Gom' u h := by sorry

alias «Formalism».«L2».«SG».«Pf».«ScalarFramePf».«Gom'_frameAct» := P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__frameAct_77f4e667ca94
