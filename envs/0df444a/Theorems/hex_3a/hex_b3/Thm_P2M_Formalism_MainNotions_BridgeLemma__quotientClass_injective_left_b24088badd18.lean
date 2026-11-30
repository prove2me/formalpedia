-- Prove2me | Theorems.hex_3a.hex_b3.Thm_P2M_Formalism_MainNotions_BridgeLemma__quotientClass_injective_left_b24088badd18
-- name    : P2M_Formalism_MainNotions_BridgeLemma__quotientClass_injective_left_b24088badd18
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:00:41.020739+00:00
-- url     : https://prove2.me/theorems/3ab39bfc-b0d4-57df-a6db-b40eb09191de
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  quotient Class injective left b24088badd18: P2 M Formalism Main Notions Bridge Lemma  quotient Class injective left b24088badd18
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  quotient Class injective left b24088badd18 construction uses the P2 M Formalism Main Notions Bridge Lemma  quotient Class injective left b24088badd18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FlagStabilizerMemIsotropic.lean#L60-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FlagStabilizerMemIsotropic.lean#L60-L83

import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
import Definitions.hex_a7.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FlagStabilizerMemIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (hT : Tu D u ≠ 0) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include hT hz

theorem P2M_Formalism_MainNotions_BridgeLemma__quotientClass_injective_left_b24088badd18 {w w' : (D.sp.X 0).V} {c c' : D.host.E} (h : quotientClass D u F0 he w c = quotientClass D u F0 he w' c') :
    w = w' := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«quotientClass_injective_left» := P2M_Formalism_MainNotions_BridgeLemma__quotientClass_injective_left_b24088badd18
