-- Prove2me | solution 1 for GlobalTheory.FinPl.DatumBack.exists_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:13:13.453765+00:00
-- url     : https://prove2.me/submissions/884e229c-4652-41be-93f7-e69e250ffa30

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuum
import Theorems.hex_db.hex_2a.Thm_GlobalTheory_FinPl_DatumBack_ind_nsmul_mem_of_ne_zero
import Theorems.hex_35.hex_39.Thm_GlobalTheory_FinPl_DatumBack_ind_mem_of_ind_nsmul
import Theorems.hex_1a.hex_a4.Thm_GlobalTheory_FinPl_DatumBack_isSBHalf_of_mem_waveSpan
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_FinPl_DatumBack_heisO_zero_left
import Theorems.hex_c1.hex_81.Thm_GlobalTheory_FinPl_DatumBack_mem_reach
import Theorems.hex_7e.hex_fe.Thm_GlobalTheory_FinPl_DatumBack_reach_trans
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_FinPl_DatumBack_reach_modul
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_6b.hex_50.Thm_GlobalTheory_PlaceDatum_mem_waveSpan
import Theorems.hex_8f.hex_72.Thm_GlobalTheory_PlaceModel_halfInd_eq_ind
import Theorems.hex_a5.hex_ca.Thm_GlobalTheory_PlaceModel_half_div
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_PlaceModel_inv_smul_nsmul
import Theorems.hex_35.hex_2d.Thm_GlobalTheory_PlaceModel_isBichar_symplO
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.DatumBack
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.FinPl.OverProof GlobalTheory.FinPl.LatMem
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.FinPl.DatumBack
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {e : AE D} (hec : e * cA D e = 0) (Λ : AddSubgroup (WO S T))
    (hLL' : ∀ u ∈ Λ ⊓ half S T e, ∀ y ∈ Λ ⊓ half S T (cA D e), ψ (symplO S T u y) = 1)
    (hX : ∀ x ∈ half S T e, (∀ y ∈ Λ ⊓ half S T (cA D e), ψ (symplO S T x y) = 1) → x ∈ Λ ⊓ half S T e)
    (hfin : ∀ k : ℕ, 0 < k → ∃ R : Set (WO S T), R.Finite ∧
      ∀ t ∈ Λ ⊓ half S T e, ∃ r ∈ R, ∃ u ∈ Λ ⊓ half S T e, t = r + k • u)
    (hdX : ∀ x ∈ half S T e, ∃ k : ℕ, 0 < k ∧ k • x ∈ Λ) (hdY : ∀ y ∈ half S T (cA D e), ∃ k : ℕ, 0 < k ∧ k • y ∈ Λ)
    {Φ : WO S T → ℂ} (hΦ : IsSBHalf e Λ Φ) (h0 : Φ ≠ 0) :
    ∃ c : WO S T →₀ ℂ, (∀ u ∈ c.support, u ∈ half S T (e + cA D e)) ∧
      ∀ f₀ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) e Λ 1 f₀ Tm → Tm (halfInd e Λ) = comb ψ S T c (Tm Φ) := by
  have tf : ∀ k : ℕ, 0 < k → Function.Injective fun t : WO S T => k • t := fun k hk a b hab => by
    rw [← inv_smul_nsmul S T hk a, ← inv_smul_nsmul S T hk b]
    exact congrArg _ hab
  have hb := isBichar_symplO S T ψ
  have hce : cA D e * e = 0 := by rw [mul_comm, hec]
  have hsb := isSBHalf_of_mem_waveSpan ψ e Λ hLL' hdX hdY
  obtain ⟨h1, k, hk, h2, h3⟩ := hΦ
  have hW : Φ ∈ waveSpan (fun x y : WO S T => ψ (symplO S T x y)) (half S T e) (half S T (cA D e))
      (Λ ⊓ half S T e) :=
    mem_waveSpan hb inf_le_right inf_le_right hLL' hX (half_div S T e) (half_div S T _) tf hfin Φ
      (fun t ht => (isHalf_iff S T).1 (h1 t ht)) k hk (fun u hu => h2 u hu.1 ((isHalf_iff S T).2 hu.2))
      fun t ht => ⟨h3 t ht, (half S T e).nsmul_mem ((isHalf_iff S T).1 (h1 t ht)) _⟩
  have hM : Φ ∈ reach ψ e Λ Φ := mem_reach.2 ⟨hW, Finsupp.single 0 1, fun u hu => by
    classical
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hu)]; exact zero_mem _, fun f₀ Tm _ => by
    rw [comb_eq_lc, Finsupp.linearCombination_single, one_smul, heisO_zero_left]⟩
  have hK := ind_nsmul_mem_of_ne_zero (reach ψ e Λ Φ) hb inf_le_right inf_le_right hLL' hX (half_div S T e) (half_div S T _) tf hfin
    (reach_trans hce hsb) (reach_modul hec hsb) Φ hM (fun t ht => (isHalf_iff S T).1 (h1 t ht)) k hk
    (fun u hu => h2 u hu.1 ((isHalf_iff S T).2 hu.2))
    (fun t ht => ⟨h3 t ht, (half S T e).nsmul_mem ((isHalf_iff S T).1 (h1 t ht)) _⟩) h0
  have hL := ind_mem_of_ind_nsmul (reach ψ e Λ Φ) inf_le_right (reach_trans hce hsb) k (hfin k hk) hK
  rw [← halfInd_eq_ind] at hL
  exact (mem_reach.1 hL).2
end GlobalTheory.FinPl.DatumBack
