-- Prove2me | Theorems.hex_09.hex_2f.Thm_GlobalTheory_LineQuot_pullRatio_smul_eq
-- name    : GlobalTheory.LineQuot.pullRatio_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:33.384374+00:00
-- url     : https://prove2.me/theorems/092f792f-62ee-5798-9d49-43a73d1dfea0
-- title:
--   Line Quot: pull Ratio smul eq
-- statement:
--   The Line Quot construction uses the pull Ratio smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveMapUniqueOfRelation.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveMapUniqueOfRelation.lean#L30-L34

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_58.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveMapUniqueOfRelation
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.LineQuot

theorem GlobalTheory.LineQuot.pullRatio_smul_eq {k : Type} [CommRing k] {N : ℕ} {T : Scheme.{0}} {L Q : T.Modules}
    {s : Fin (N + 1) → (L ⟶ Q)} {χ : T ⟶ PSpace k N} (hχ : Rel χ s) {V : T.Opens} {j : Fin (N + 1)}
    (hj : V ≤ χ ⁻¹ᵁ ProjSpace.chart k N j) (t : Γ(L, V)) (m : Fin (N + 1)) :
    (s m).app V t = ProjSpace.pullRatio χ V j hj m • (s j).app V t := by sorry
