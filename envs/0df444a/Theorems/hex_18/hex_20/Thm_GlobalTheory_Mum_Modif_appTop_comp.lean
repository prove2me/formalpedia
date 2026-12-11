-- Prove2me | Theorems.hex_18.hex_20.Thm_GlobalTheory_Mum_Modif_appTop_comp
-- name    : GlobalTheory.Mum.Modif.appTop_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:52:19.425565+00:00
-- url     : https://prove2.me/theorems/182058e9-b71b-5cbb-b442-04b2b7724295
-- title:
--   Modif: app Top comp
-- statement:
--   The Modif construction uses the app Top comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppTopBijectiveAndSurjectiveNormalDomain.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppTopBijectiveAndSurjectiveNormalDomain.lean#L38-L41

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_e0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomain
import Theorems.hex_24.hex_b2.Thm_GlobalTheory_PowMatrixLinear_appTop_comp
import Theorems.hex_ed.hex_97.Thm_GlobalTheory_SplitTorusHom_appTop_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.Modif.appTop_comp {R : Type} [CommRing R] [IsDomain R] (M : Modif R) (a : Γ(Sp R, ⊤)) :
    M.gp.appTop.hom (M.π.appTop.hom a) = (jK R).appTop.hom a := by sorry
