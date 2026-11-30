-- Prove2me | Theorems.hex_1f.hex_f6.Thm_Formalism_MainNotions_GramProductBounds_one_le_generic_gram_value
-- name    : Formalism.MainNotions.GramProductBounds.one_le_generic_gram_value
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:59.261475+00:00
-- url     : https://prove2.me/theorems/1ff6212f-7ab8-50c9-a160-384bd0d8b7f9
-- title:
--   Gram Product Bounds: one le generic gram value
-- statement:
--   The Gram Product Bounds construction uses the one le generic gram value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramFlagFamilyOfPositive.lean#L15-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramFlagFamilyOfPositive.lean#L15-L55

import Definitions.hex_37.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBound
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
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
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.GramProductBounds.one_le_generic_gram_value (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) {C' Cl Cg cb Cu cT CT C0 A : ℝ}
    (hH : Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (he : F0.e = D.sp.hypE) (hz0 : F0.z = D.zmOf u)
    (Λ : LatV D) (hΛr : IsRowLat D F0 Λ) (F' : FlagU D u') (hT' : IsTermF D Λ (lf D F0) F')
    (hgen : IsGeneric Λ (gS D) (lf D F0) F') : 1 ≤ G0 Λ (gS D) (lf D F0) F' := by sorry
