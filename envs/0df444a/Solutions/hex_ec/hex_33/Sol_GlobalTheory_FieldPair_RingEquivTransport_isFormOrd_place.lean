-- Prove2me | solution 1 for GlobalTheory.FieldPair.RingEquivTransport.isFormOrd_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:44:54.998417+00:00
-- url     : https://prove2.me/submissions/35af1fd8-b7f1-4e8c-92f4-6d9a9f709b57

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_98.hex_a2.Thm_GlobalTheory_FieldPair_RingEquivTransport_isFreeGen_map
import Theorems.hex_5f.hex_3c.Thm_GlobalTheory_FieldPair_RingEquivTransport_formMap_bijective
import Theorems.hex_47.hex_8e.Thm_GlobalTheory_FieldPair_RingEquivTransport_ord_place
import Theorems.hex_80.hex_65.Thm_GlobalTheory_FieldPair_RingEquivTransport_toRat_place
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_FieldPair_Dominates_trans
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_TopForm_IsFreeGen_formMap
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
namespace GlobalTheory.FieldPair.RingEquivTransport
theorem _root_.solution {E : Place c} {n : ℕ} {η : Forms c n} {a : ℤ} (h : E.IsFormOrd η a) :
    (place e he E).IsFormOrd (TopForm.formMap n e.toRingHom (RingHom.ext he) η) a := by
  obtain ⟨ω, hω, f, rfl, hf⟩ := h
  refine ⟨TopForm.formMap n (ringEquiv e E.ring).toRingHom (constHom e he E) ω,
    isFreeGen_map (ringEquiv e E.ring).bijective _ (formMap_bijective _ _ n) hω,
    Units.map e.toMonoidHom f, ?_, (ord_place e he E f).trans hf⟩
  rw [map_smulₛₗ, toRat_place]
  rfl
end GlobalTheory.FieldPair.RingEquivTransport
