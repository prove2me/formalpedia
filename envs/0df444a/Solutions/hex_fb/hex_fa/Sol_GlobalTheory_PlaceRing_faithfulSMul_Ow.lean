-- Prove2me | solution 1 for GlobalTheory.PlaceRing.faithfulSMul_Ow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:47:11.189852+00:00
-- url     : https://prove2.me/submissions/9ac8aced-3a06-4722-8995-7cfffe04d848

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaximalIdealIffNormLt
import Theorems.hex_73.hex_fc.Thm_GlobalTheory_EigenLieCompare_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceRing
open IsDedekindDomain NumberField ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen GlobalTheory.EigenLieCompare
namespace GlobalTheory.PlaceRing
theorem _root_.solution (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [NumberField E]
    {w : HeightOneSpectrum (𝓞 E)} [Algebra ℤ_[p] (Ow w)] : FaithfulSMul ℤ_[p] (Ow w) := by
  rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot]
  by_contra h
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p h
  have h1 : ((p : ℤ_[p]) ^ n) ∈ RingHom.ker (algebraMap ℤ_[p] (Ow w)) := by
    rw [hn]; exact Ideal.mem_span_singleton_self _
  rw [RingHom.mem_ker, map_pow, map_natCast] at h1
  have h2 : ((p : ℕ) : Ow w) ≠ 0 := by
    intro h0
    have h3 := congrArg (fun y : Ow w => Valued.v (algebraMap (Ow w) (w.adicCompletion E) y)) h0
    rw [← map_natCast (algebraMap (𝓞 E) (Ow w)), valued_algebraMap, map_zero, map_zero] at h3
    exact w.intValuation_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h3
  exact pow_ne_zero n h2 h1
end GlobalTheory.PlaceRing
