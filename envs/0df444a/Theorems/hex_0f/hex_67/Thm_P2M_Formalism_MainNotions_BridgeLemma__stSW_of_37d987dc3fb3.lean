-- Prove2me | Theorems.hex_0f.hex_67.Thm_P2M_Formalism_MainNotions_BridgeLemma__stSW_of_37d987dc3fb3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__stSW_of_37d987dc3fb3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:05.458739+00:00
-- url     : https://prove2.me/theorems/0f67ec01-4674-515c-9091-acc0e7c77364
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  st SW of 37d987dc3fb3: P2 M Formalism Main Notions Bridge Lemma  st SW of 37d987dc3fb3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  st SW of 37d987dc3fb3 construction uses the P2 M Formalism Main Notions Bridge Lemma  st SW of 37d987dc3fb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L111-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L111-L194

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)

theorem P2M_Formalism_MainNotions_BridgeLemma__stSW_of_37d987dc3fb3 {C' Cl Cg cb Cu cT CT C0 A C : ℝ} (hC : 52 + 6 * A ≤ C) (hCT : 2 * CT ≤ C ^ 2)
    (hW : ∀ Z : GramM D, classWeightAlt D * 9 ^ D.R.f ≤ HHZ D large₂.sc.b C Z)
    (hE : SameTermEquivalence D u u')
    (h23 : TermPositionCount D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C)
    (hS : SublatticeMeanBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hG : GenericThetaWeak D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C) :
    UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«stSW_of» := P2M_Formalism_MainNotions_BridgeLemma__stSW_of_37d987dc3fb3
