-- Prove2me | Theorems.hex_46.hex_dc.Thm_GlobalTheory_geomPoints_factor_henselian_of_specializes
-- name    : GlobalTheory.geomPoints_factor_henselian_of_specializes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:38:11.804583+00:00
-- url     : https://prove2.me/theorems/46dcdba3-6a6a-5410-886c-78fc1ba7dee8
-- title:
--   Global Theory: geom Points factor henselian of specializes
-- statement:
--   The Global Theory construction uses the geom Points factor henselian of specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeomPointsFactorHenselianOfSpecializes.lean#L17-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeomPointsFactorHenselianOfSpecializes.lean#L17-L58

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_d4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateCondCongr
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsIntClosedLocalizationAndQuotient
import Definitions.hex_73.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootSubMemOfEvalMem
import Definitions.hex_05.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineRingHomPairOfSpecializesStatement
import Definitions.hex_b7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralDomainExtensionWithMonicRootsStatement
import Definitions.hex_a3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtendOfIsIntegralIsAlgClosedStatement
import Definitions.hex_9b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeomPointsFactorHenselianOfSpecializes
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
open GlobalTheory
open Polynomial

theorem GlobalTheory.geomPoints_factor_henselian_of_specializes :
  ∀ {X : Scheme.{0}} {k k' : Type} [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] (x : Sp k ⟶ X) (x' : Sp k' ⟶ X) (u : Sp k) (u' : Sp k'), x'.base u' ⤳ x.base u → ∃ (R : Type) (_ : CommRing R) (_ : HenselianLocalRing R) (_ : IsAlgClosed (IsLocalRing.ResidueField R)) (r : Sp R ⟶ X) (i : Sp k ⟶ Sp R) (i' : Sp k' ⟶ Sp R), i ≫ r = x ∧ i' ≫ r = x' := by sorry
