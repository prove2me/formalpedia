-- Prove2me | Theorems.hex_30.hex_07.Thm_Formalism_MainNotions_PDVS_familyNonvanishing_of
-- name    : Formalism.MainNotions.PDVS.familyNonvanishing_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:14:08.943573+00:00
-- url     : https://prove2.me/theorems/3007f25d-7298-4dca-a76c-ce51b745c246
-- title:
--   PDVS: family Nonvanishing of
-- statement:
--   The PDVS construction uses the family Nonvanishing of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FunctionModelRallisFromInputs.lean#L645-L649
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FunctionModelRallisFromInputs.lean#L645-L649

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] Loc2.gaGrp Loc2.msQ
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.PDVS.familyNonvanishing_of (UF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Loc2 (Fm.D x i) (Fm.ex x hx i).th) (h : Conclusion2Family Fm UF)
    (hp : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaPositivityCondition (Fm.D x i) (Fm.ex x hx i).th)
    (hb : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), adm2b (UF x hx i))
    (hc : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), adm2c (UF x hx i)) : familyNonvanishing Fm := by sorry
