-- Prove2me | Theorems.hex_37.hex_1f.Thm_GlobalTheory_LineQuot_exists_taut_quot
-- name    : GlobalTheory.LineQuot.exists_taut_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:22.54031+00:00
-- url     : https://prove2.me/theorems/371f187e-631f-5dc4-9e6d-1aa0f0b46207
-- title:
--   Line Quot: exists taut quot
-- statement:
--   The Line Quot construction uses the exists taut quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveMapUniversalLine.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveMapUniversalLine.lean#L13-L37

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_a9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveMapUniversalLine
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
noncomputable section
open GlobalTheory GlobalTheory.LineQuot
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.LineQuot.exists_taut_quot : ∀ (k : Type) [CommRing k] (N : ℕ) (T : Scheme.{0}) (φ : T ⟶ PSpace k N) (L : T.Modules), IsVB L 1 → ∃ (Q : T.Modules) (s : Fin (N + 1) → (L ⟶ Q)), IsVB Q 1 ∧ JointEpi s ∧ Rel φ s := by sorry
