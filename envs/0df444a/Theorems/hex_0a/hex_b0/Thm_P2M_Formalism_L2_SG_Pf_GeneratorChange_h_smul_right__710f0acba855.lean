-- Prove2me | Theorems.hex_0a.hex_b0.Thm_P2M_Formalism_L2_SG_Pf_GeneratorChange_h_smul_right__710f0acba855
-- name    : P2M_Formalism_L2_SG_Pf_GeneratorChange_h_smul_right__710f0acba855
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:14:05.07349+00:00
-- url     : https://prove2.me/theorems/0ab071e5-1a12-5d50-8a8c-ebdf662b933f
-- title:
--   P2 M Formalism L2 SG Pf Generator Change h smul right  710f0acba855: P2 M Formalism L2 SG Pf Generator Change h smul right  710f0acba855
-- statement:
--   The P2 M Formalism L2 SG Pf Generator Change h smul right  710f0acba855 construction uses the P2 M Formalism L2 SG Pf Generator Change h smul right  710f0acba855 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GeneratorChange.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GeneratorChange.lean#L30-L31

import Mathlib
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Theorems.hex_5a.hex_d0.Thm_P2M_Formalism_L2_SG_CntLocal_h_smul_right__93c7534efb6d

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)

theorem P2M_Formalism_L2_SG_Pf_GeneratorChange_h_smul_right__710f0acba855 (x y : V) (c : E) : H.h x (c • y) = M.L.cj c * H.h x y := by sorry

alias «Formalism».«L2».«SG».«Pf».«GeneratorChange».«h_smul_right'» := P2M_Formalism_L2_SG_Pf_GeneratorChange_h_smul_right__710f0acba855
