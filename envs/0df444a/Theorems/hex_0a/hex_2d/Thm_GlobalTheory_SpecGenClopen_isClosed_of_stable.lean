-- Prove2me | Theorems.hex_0a.hex_2d.Thm_GlobalTheory_SpecGenClopen_isClosed_of_stable
-- name    : GlobalTheory.SpecGenClopen.isClosed_of_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:36.298372+00:00
-- url     : https://prove2.me/theorems/0a2dd475-c492-5de4-8a5a-db96d1c51aae
-- title:
--   Spec Gen Clopen: is Closed of stable
-- statement:
--   The Spec Gen Clopen construction uses the is Closed of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenOfSpecializesIff.lean#L16-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenOfSpecializesIff.lean#L16-L44

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_d4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateCondCongr
import Definitions.hex_58.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenOfSpecializesIff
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
set_option autoImplicit false
noncomputable section
open Set Topology
open GlobalTheory GlobalTheory.SpecGenClopen

theorem GlobalTheory.SpecGenClopen.isClosed_of_stable (X : Scheme.{0}) [IsLocallyNoetherian X] (T : Set X)
    (hs : StableUnderSpecialization T) (hg : StableUnderGeneralization T) : IsClosed T := by sorry
