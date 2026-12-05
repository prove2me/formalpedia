-- Prove2me | solution 1 for GlobalTheory.FieldPair.Model.klt_smul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:54:12.499587+00:00
-- url     : https://prove2.me/submissions/2c07b20b-3f8b-4c8d-bff3-790d02304d5d

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_5c.hex_3f.Thm_GlobalTheory_FieldPair_Model_disc_smul
import Theorems.hex_7c.hex_84.Thm_GlobalTheory_FieldPair_Klt_lt_disc
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Model
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}
namespace GlobalTheory.FieldPair.Model
theorem _root_.solution [PerfectField k] {x : Fin n → K} (hx : TrBasis c x) (R : Subring K)
    {η : Forms c n} {f : K} (hf : f ≠ 0) (φ : K →₀ ℚ) :
    Klt c n R (f • η) (φ + Finsupp.single f 1) ↔ Klt c n R η φ := by
  have h0 : (φ + Finsupp.single f 1 : K →₀ ℚ) 0 = φ 0 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hf.symm, add_zero]
  constructor
  · intro h
    have hη : η ≠ 0 := fun e => h.1 (by rw [e, smul_zero])
    exact ⟨hη, h0 ▸ h.2.1, fun E hE => disc_smul hx E hη hf φ ▸ h.lt_disc hE⟩
  · intro h
    exact ⟨smul_ne_zero hf h.1, h0 ▸ h.2.1,
      fun E hE => (disc_smul hx E h.1 hf φ).symm ▸ h.lt_disc hE⟩
end GlobalTheory.FieldPair.Model
