-- Prove2me | Theorems.hex_41.hex_e3.Thm_GlobalTheory_AV_KerKill_flat_of_isFinite_field
-- name    : GlobalTheory.AV.KerKill.flat_of_isFinite_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:17:26.024541+00:00
-- url     : https://prove2.me/theorems/41e30d5b-31c1-59c3-8542-854cef069c63
-- title:
--   Ker Kill: flat of is Finite field
-- statement:
--   The Ker Kill construction uses the flat of is Finite field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyFiniteHomKernelKilledByNat.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyFiniteHomKernelKilledByNat.lean#L16-L35

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f0.hex_4c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteGroupHomKernelPullback
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIdPowEqOneOfIsFiniteOfFlat
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyFiniteHomKernelKilledByNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.KerKill

theorem GlobalTheory.AV.KerKill.flat_of_isFinite_field (K : Type) [Field K] (H : Over (Sp K)) [GrpObj H] (hf : IsFinite H.hom) :
    Flat H.hom := by sorry
