-- Prove2me | Theorems.hex_01.hex_2a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Lsub_integral_879ee2aa045a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_Lsub_integral_879ee2aa045a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:11.453123+00:00
-- url     : https://prove2.me/theorems/012acf2e-60a4-5242-9d33-9679bbee165c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Lsub integral 879ee2aa045a: P2 M Formalism Main Notions Bridge Lemma  rows Lsub integral 879ee2aa045a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Lsub integral 879ee2aa045a construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Lsub integral 879ee2aa045a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L512-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L512-L535

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T : E}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_Lsub_integral_879ee2aa045a (Λ : Submodule (𝓞 E) S.V) (hΛ : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (F : LFlag S r T) :
    ∀ x ∈ Lsub Λ F, ∀ y ∈ Lsub Λ F, ∃ o : 𝓞 E, (o : E) = S.hT y x := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_Lsub_integral» := P2M_Formalism_MainNotions_BridgeLemma__rows_Lsub_integral_879ee2aa045a
