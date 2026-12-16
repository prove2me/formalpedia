-- Prove2me | Theorems.hex_3a.hex_af.Thm_GlobalTheory_SmallTrait_spMap_field_point
-- name    : GlobalTheory.SmallTrait.spMap_field_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:52:33.440486+00:00
-- url     : https://prove2.me/theorems/3aaf69cd-83e4-5f27-9dd7-9797718fbf0a
-- title:
--   Small Trait: sp Map field point
-- statement:
--   The Small Trait construction uses the sp Map field point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrDegenerationUniformization.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrDegenerationUniformization.lean#L48-L53

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_43.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCompleteDvrExtensionStatement
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_2c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingOfMinimal
import Definitions.hex_26.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapClosedPointOfSurjective
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_2f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrDegenerationUniformization
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.BdDim GlobalTheory.Models GlobalTheory.LN GlobalTheory.Toroidal GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SmallTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.SmallTrait.spMap_field_point {A V K : Type} [CommRing A] [CommRing V] [Field K] (φ : A →+* V) (i : V →+* K)
    (hi : Function.Injective i) (p : Sp K) : ((spMap i ≫ spMap φ) p).asIdeal = RingHom.ker φ := by sorry
