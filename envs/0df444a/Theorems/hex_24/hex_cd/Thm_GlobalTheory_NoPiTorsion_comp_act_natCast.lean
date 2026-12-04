-- Prove2me | Theorems.hex_24.hex_cd.Thm_GlobalTheory_NoPiTorsion_comp_act_natCast
-- name    : GlobalTheory.NoPiTorsion.comp_act_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:46.363912+00:00
-- url     : https://prove2.me/theorems/24cda517-0582-5083-a714-8415c2e64637
-- title:
--   No Pi Torsion: comp act nat Cast
-- statement:
--   The No Pi Torsion construction uses the comp act nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePointsAbelianVarietyOfNoPiTorsion.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePointsAbelianVarietyOfNoPiTorsion.lean#L46-L48

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_dd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePointsAbelianVarietyOfNoTorsion
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_f9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKerIntegralCombinationEndoLePowStatement
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsAbelianVarietyOfNoPiTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
open GlobalTheory GlobalTheory.NoPiTorsion
variable {E : Type} [Field E] [NumberField E] {k : Type} [Field k] {A : Over (Sp k)} [GrpObj A]

theorem GlobalTheory.NoPiTorsion.comp_act_natCast (act : OAct (𝓞 E) A) (x : 𝟙_ (Over (Sp k)) ⟶ A) (n : ℕ) :
    x ≫ act.act (n : 𝓞 E) = x ^ n := by sorry
