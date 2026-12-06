-- Prove2me | solution 2 for GlobalTheory.UnramIdem.exists_hom_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:17.135171+00:00
-- url     : https://prove2.me/submissions/27f332fc-b39a-4d19-aaf7-6a04d0a69208

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Theorems.hex_36.hex_65.Thm_GlobalTheory_UnramIdem_tilt_pow
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_UnramIdem_exists_gen
import Theorems.hex_32.hex_f9.Thm_GlobalTheory_UnramIdem_exists_vec
import Theorems.hex_22.hex_23.Thm_GlobalTheory_UnramIdem_unit_diff
import Theorems.hex_27.hex_f3.Thm_GlobalTheory_UnramIdem_exists_hom
import Theorems.hex_91.hex_39.Thm_GlobalTheory_MemLoc_exists_isTiltOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]
variable {K LL : FinExt l} {ι : Type} [Fintype ι] (emb : ι → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1))
namespace GlobalTheory.UnramIdem
theorem _root_.solution (hcard : Module.finrank ℚ_[l] ↥(K0 K) ≤ Fintype.card ι)
    [FiniteDimensional ℚ_[l] ↥(K0 K)] {M : ℕ}
    (hsep : ∀ i j, i ≠ j → ∃ w : ↥(K0 K), w ^ M = 1 ∧ emb i w ≠ emb j w)
    (N : ℕ) (hN : 0 < N) (hlN : ¬ l ∣ N) (hMN : M ∣ N) : ∃ (c : ↥(K0 K)) (xb : OCb l)
      (o : ι → ↥(OL LL)) (u : (ι → ↥(OL LL)) →ₐ[↥(OL LL)] RA LL), c ^ N = 1 ∧
      IsTiltOf (c : Om l) N xb ∧ (∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c) ∧
      (∀ i j, i ≠ j → IsUnit (o i - o j)) ∧
      ∀ (c' : ↥(K0 K)) (m : ℕ), m ∣ N → c' ^ m = 1 → ∀ xb' : OCb l, IsTiltOf (c' : Om l) m xb' →
        ∀ o' : ι → ↥(OL LL), (∀ i, ((o' i : ↥(OL LL)) : ↥LL.1) = emb i c') →
          u o' = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] WittVector.teichmuller l xb' := by
  obtain ⟨c, hc, hgen⟩ := exists_gen (F := ↥(K0 K)) hN
  obtain ⟨o, ho⟩ := exists_vec emb hN hc
  obtain ⟨xb, hxb⟩ := GlobalTheory.MemLoc.exists_isTiltOf (c : Om l) N hN hlN (congrArg Subtype.val hc)
  have hu := unit_diff emb hN hlN hc (fun i j hij e => by
    obtain ⟨w, hw, hne⟩ := hsep i j hij
    obtain ⟨d, rfl⟩ := hMN
    obtain ⟨k, rfl⟩ := hgen w (by rw [pow_mul, hw, one_pow])
    exact hne (by rw [map_pow, map_pow, e])) ho
  obtain ⟨u, hu'⟩ := exists_hom emb hcard hN hc ho hu hxb
  refine ⟨c, xb, o, u, hc, hxb, ho, hu, fun c' m hm hc' xb' hxb' o' ho' => ?_⟩
  obtain ⟨k, rfl⟩ := hgen c' (by
    obtain ⟨d, rfl⟩ := hm
    rw [pow_mul, hc', one_pow])
  have e1 : o' = o ^ k := funext fun i => Subtype.ext (by
    rw [ho', Pi.pow_apply, SubmonoidClass.coe_pow, ho, map_pow])
  rw [e1, tilt_pow hlN hm hxb hxb', map_pow, map_pow, hu', Algebra.TensorProduct.tmul_pow, one_pow]
end GlobalTheory.UnramIdem
