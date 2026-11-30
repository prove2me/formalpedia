-- Prove2me | Theorems.hex_27.hex_2f.Thm_P2M_Formalism_MainNotions_BridgeLemma__inner_z_orth_embedding_eq_zero_913ea85c97db
-- name    : P2M_Formalism_MainNotions_BridgeLemma__inner_z_orth_embedding_eq_zero_913ea85c97db
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:59:55.091138+00:00
-- url     : https://prove2.me/theorems/272fe743-95da-522f-9859-b0187e9f10ac
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  inner z orth embedding eq zero 913ea85c97db: P2 M Formalism Main Notions Bridge Lemma  inner z orth embedding eq zero 913ea85c97db
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  inner z orth embedding eq zero 913ea85c97db construction uses the P2 M Formalism Main Notions Bridge Lemma  inner z orth embedding eq zero 913ea85c97db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L57-L59

import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MemSupIsotropicOfDualPairing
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u) (Λ : LatV D)
include he hz

theorem P2M_Formalism_MainNotions_BridgeLemma__inner_z_orth_embedding_eq_zero_913ea85c97db (x : (D.sp.X 0).V) : (hS D).hT F0.z (D.sp.iXY 0 x) = 0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«inner_z_orth_embedding_eq_zero» := P2M_Formalism_MainNotions_BridgeLemma__inner_z_orth_embedding_eq_zero_913ea85c97db
