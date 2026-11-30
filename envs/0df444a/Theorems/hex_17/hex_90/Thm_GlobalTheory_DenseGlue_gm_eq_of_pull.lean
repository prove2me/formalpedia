-- Prove2me | Theorems.hex_17.hex_90.Thm_GlobalTheory_DenseGlue_gm_eq_of_pull
-- name    : GlobalTheory.DenseGlue.gm_eq_of_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:17:55.52213+00:00
-- url     : https://prove2.me/theorems/17909805-0d97-4994-80d1-d9d0c6c58ffb
-- title:
--   Dense Glue: gm eq of pull
-- statement:
--   The Dense Glue construction uses the gm eq of pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L175-L180

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue

theorem GlobalTheory.DenseGlue.gm_eq_of_pull {Q P : Scheme.{0}} (J : Q ⟶ P) [IsOpenImmersion J] (q : Q) {O O' : P.Opens}
    (h : J q ∈ O) (h' : J q ∈ O') {s : Γ(P, O)ˣ} {t : Γ(P, O')ˣ} (hst : gm J q O s = gm J q O' t) :
    gm (𝟙 P) (J q) O s = gm (𝟙 P) (J q) O' t := by sorry
