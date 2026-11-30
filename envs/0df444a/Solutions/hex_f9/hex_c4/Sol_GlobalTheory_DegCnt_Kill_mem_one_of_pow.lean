-- Prove2me | solution 1 for GlobalTheory.DegCnt.Kill.mem_one_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:29:28.613136+00:00
-- url     : https://prove2.me/submissions/63994636-ea86-444c-81f9-115f6a643143

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Theorems.hex_00.hex_eb.Thm_GlobalTheory_UnimodQuot_mem_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
omit [NumberField K] [StarRing K]
namespace GlobalTheory.DegCnt.Kill
theorem _root_.solution (γ : 𝓞 K) {w : K} {s : ℕ} (hs : 0 < s) (ε : ℤˣ) {t : K} (ht : t ∈ (1 : Submodule (𝓞 K) K))
    (h : (γ : K) * w ^ s = ((ε : ℤ) : K) * t) : (γ : K) * w ∈ (1 : Submodule (𝓞 K) K) := by
  rw [mem_one_iff] at ht ⊢
  apply IsIntegral.of_pow hs
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have : ((γ : K) * w) ^ (s + 1) = (γ : K) ^ s * (((ε : ℤ) : K) * t) := by
    rw [← h, Nat.succ_eq_add_one]; ring
  rw [this]
  exact (γ.isIntegral_coe.pow s).mul ((isIntegral_algebraMap (R := ℤ) (x := (ε : ℤ))).mul ht)
end GlobalTheory.DegCnt.Kill
