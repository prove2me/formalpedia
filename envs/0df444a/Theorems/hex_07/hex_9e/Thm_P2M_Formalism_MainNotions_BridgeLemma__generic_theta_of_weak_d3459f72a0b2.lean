-- Prove2me | Theorems.hex_07.hex_9e.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_theta_of_weak_d3459f72a0b2
-- name    : P2M_Formalism_MainNotions_BridgeLemma__generic_theta_of_weak_d3459f72a0b2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:00:01.644499+00:00
-- url     : https://prove2.me/theorems/079e5059-7434-5db0-bc0c-228727427c0d
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  generic theta of weak d3459f72a0b2: P2 M Formalism Main Notions Bridge Lemma  generic theta of weak d3459f72a0b2
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  generic theta of weak d3459f72a0b2 construction uses the P2 M Formalism Main Notions Bridge Lemma  generic theta of weak d3459f72a0b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L85-L89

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

theorem P2M_Formalism_MainNotions_BridgeLemma__generic_theta_of_weak_d3459f72a0b2 {C' Cl Cg cb Cu cT CT C0 A C : ℝ}
    (h : GenericThetaWeak D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C) : GenericThetaSublattice D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«generic_theta_of_weak» := P2M_Formalism_MainNotions_BridgeLemma__generic_theta_of_weak_d3459f72a0b2
