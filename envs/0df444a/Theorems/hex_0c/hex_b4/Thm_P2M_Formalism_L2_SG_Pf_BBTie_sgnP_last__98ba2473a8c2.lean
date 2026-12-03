-- Prove2me | Theorems.hex_0c.hex_b4.Thm_P2M_Formalism_L2_SG_Pf_BBTie_sgnP_last__98ba2473a8c2
-- name    : P2M_Formalism_L2_SG_Pf_BBTie_sgnP_last__98ba2473a8c2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:56:48.347452+00:00
-- url     : https://prove2.me/theorems/0cb424d4-98a2-5795-ba80-c21be6085abd
-- title:
--   P2 M Formalism L2 SG Pf BBTie sgn P last  98ba2473a8c2: P2 M Formalism L2 SG Pf BBTie sgn P last  98ba2473a8c2
-- statement:
--   The P2 M Formalism L2 SG Pf BBTie sgn P last  98ba2473a8c2 construction uses the P2 M Formalism L2 SG Pf BBTie sgn P last  98ba2473a8c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1127-L1131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1127-L1131

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)

theorem P2M_Formalism_L2_SG_Pf_BBTie_sgnP_last__98ba2473a8c2 (p : PlF D) : sgnP D p (Fin.last D.R.rS) = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«BBTie».«sgnP_last₂» := P2M_Formalism_L2_SG_Pf_BBTie_sgnP_last__98ba2473a8c2
