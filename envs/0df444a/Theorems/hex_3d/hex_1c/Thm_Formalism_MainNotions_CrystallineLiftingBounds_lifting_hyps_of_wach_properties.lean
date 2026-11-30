-- Prove2me | Theorems.hex_3d.hex_1c.Thm_Formalism_MainNotions_CrystallineLiftingBounds_lifting_hyps_of_wach_properties
-- name    : Formalism.MainNotions.CrystallineLiftingBounds.lifting_hyps_of_wach_properties
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:53:42.600528+00:00
-- url     : https://prove2.me/theorems/3d1c7d65-81f8-5f02-bfd9-aa6732194094
-- title:
--   Crystalline Lifting Bounds: lifting hyps of wach properties
-- statement:
--   The Crystalline Lifting Bounds construction uses the lifting hyps of wach properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CrystallineLiftingBounds.lean#L131-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CrystallineLiftingBounds.lean#L131-L159

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingBounds
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations

theorem Formalism.MainNotions.CrystallineLiftingBounds.lifting_hyps_of_wach_properties (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : Formalism.MainNotions.DeltaInvariantLattices.ConclusionL D.loc HW D.locA F Cm) (h17 : adm17 D HW F) (h18 : adm18 D HW F)
    (h19 : adm19 D HW F) (h20 : adm20 D HW F) (h21 : adm21 D HW F) (h22 : adm22 D HW F) (h23 : adm23 D HW F) : admitted D HW F Cm := by sorry
