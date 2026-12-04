-- Prove2me | Theorems.hex_02.hex_86.Thm_GlobalTheory_T_exists_affine_ring_hom_pair_of_specializes
-- name    : GlobalTheory.T.exists_affine_ring_hom_pair_of_specializes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:51.496479+00:00
-- url     : https://prove2.me/theorems/0286ea95-6a4a-51ba-b8f3-8979981f32d2
-- title:
--   T: exists affine ring hom pair of specializes
-- statement:
--   The T construction uses the exists affine ring hom pair of specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineRingHomPairOfSpecializesStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineRingHomPairOfSpecializesStatement.lean#L10-L11

import Mathlib
import Definitions.hex_37.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineRingHomPairOfSpecializes
import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_d4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateCondCongr
import Definitions.hex_05.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineRingHomPairOfSpecializesStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel GlobalTheory.UPelLevel
open scoped CategoryTheory.Obj TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_affine_ring_hom_pair_of_specializes : ∀ {X : Scheme.{0}} {k k' : Type} [Field k] [Field k'] (x : Sp k ⟶ X) (x' : Sp k' ⟶ X) (u : Sp k) (u' : Sp k'), x'.base u' ⤳ x.base u → ∃ (B : Type) (_ : CommRing B) (g : B →+* k) (g' : B →+* k') (ρ : Sp B ⟶ X), RingHom.ker g' ≤ RingHom.ker g ∧ spMap g ≫ ρ = x ∧ spMap g' ≫ ρ = x' := by sorry
