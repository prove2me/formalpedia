-- Prove2me | solution 1 for GlobalTheory.LayerJumps.layer_DdR_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:44.123876+00:00
-- url     : https://prove2.me/submissions/f4b4824c-7a5d-4e2b-8cba-93d48cca1bbc

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_f2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LayerDdRBounds
import Theorems.hex_06.hex_01.Thm_GlobalTheory_LayerJumps_rTensor_mem_filV
import Theorems.hex_61.hex_84.Thm_GlobalTheory_LayerJumps_rTensor_mem_DdR
import Theorems.hex_df.hex_e3.Thm_GlobalTheory_LayerJumps_exists_sum_comp
import Theorems.hex_07.hex_92.Thm_GlobalTheory_LayerJumps_sum_rTensor
import Theorems.hex_bb.hex_29.Thm_GlobalTheory_LayerJumps_factor_bounds
import Theorems.hex_f7.hex_38.Thm_GlobalTheory_LayerJumps_matRepL_apply
import Theorems.hex_93.hex_59.Thm_GlobalTheory_LayerJumps_colMap_equi
import Theorems.hex_5f.hex_3c.Thm_GlobalTheory_LayerJumps_colMap_inj
import Theorems.hex_4a.hex_6d.Thm_GlobalTheory_LayerJumps_card_emb_of_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_Per_FontaineBound_isField_of_tied
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.LayerJumps
open Module
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LayerJumps
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K L₀ : FinExt l) (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (a : ℕ) (Cl : Set (↥(GK K) →* GL (Fin a) (Om l))) (J : (↥K.1 →ₐ[ℚ_[l]] Om l) → Multiset ℤ) (N : ℕ), (∀ (τ : ↥K.1 →ₐ[ℚ_[l]] Om l) (x : ↥K.1), τ x ∈ L₀.1) → (∀ τ, ∀ n ∈ J τ, |n| ≤ N) → ∀ (d : ℕ) (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (Ly : Layer L₀ Cl ρ), (∀ ρ₁ ∈ Cl, (∀ (L : FinExt l) (r' : ↥(GK K) →* GL (Fin a) ↥L.1) (R : Representation ↥L.1 ↥(GK K) (Fin a → ↥L.1)), L₀.1 ≤ L.1 → (∀ g v, R g v = (r' g).val *ᵥ v) → (∀ g i j, (((r' g).val i j : ↥L.1) : Om l) = (ρ₁ g).val i j) → IsSst P R ∧ ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] ↥L.1) (n : ℤ), multV (P.PD K) R τ n = ((J (L.1.val.comp τ)).count n : ℤ))) → (DdR (P.PD K) (qRep ρ) ≤ FilV (P.PD K) (LL := ℚ_[l]) (V := Fin d → ℚ_[l]) (-(N : ℤ)) ∧ DdR (P.PD K) (qRep ρ) ⊓ FilV (P.PD K) (LL := ℚ_[l]) (V := Fin d → ℚ_[l]) ((N : ℤ) + 1) = ⊥) := by
  intro l _ K L₀ P AI T a Cl J N hK hJ d ρ Ly hCl
  have hF : IsField P.R.BdR := GlobalTheory.Per.FontaineBound.isField_of_tied T
  have fac : ∀ k : Fin Ly.m,
      DdR (P.PD K) (matRepL (Ly.L k) (repL (Ly.L k) (Ly.rep k) (Ly.rep_mem k))) ≤
          FilV (P.PD K) (LL := ↥(Ly.L k).1) (V := Fin a → ↥(Ly.L k).1) (-(N : ℤ)) ∧
        DdR (P.PD K) (matRepL (Ly.L k) (repL (Ly.L k) (Ly.rep k) (Ly.rep_mem k))) ⊓
          FilV (P.PD K) (LL := ↥(Ly.L k).1) (V := Fin a → ↥(Ly.L k).1) ((N : ℤ) + 1) = ⊥ := by
    intro k
    have := (Ly.L k).2
    have := K.2
    letI : Fintype (↥K.1 →ₐ[ℚ_[l]] ↥(Ly.L k).1) := Fintype.ofFinite _
    have hcl := hCl (Ly.rep k) (Ly.mem k) (Ly.L k) (repL (Ly.L k) (Ly.rep k) (Ly.rep_mem k))
      (matRepL (Ly.L k) (repL (Ly.L k) (Ly.rep k) (Ly.rep_mem k))) (Ly.le k)
      (fun g v => matRepL_apply _ _ g v) (fun g i j => rfl)
    exact factor_bounds (P.PD K) (card_emb_of_le K L₀ (Ly.L k) hK (Ly.le k)) hF _
      (fun τ => J ((Ly.L k).1.val.comp τ)) N (fun τ => hJ _) hcl.2
  obtain ⟨gi, hgi⟩ := exists_sum_comp (fun kc : Fin Ly.m × Fin a => colMap Ly kc.1 kc.2) (colMap_inj Ly)
  have hsum := sum_rTensor (BdR := P.R.BdR) _ gi hgi
  have hD : ∀ (kc : Fin Ly.m × Fin a) x, x ∈ DdR (P.PD K) (qRep ρ) →
      (colMap Ly kc.1 kc.2).rTensor P.R.BdR x ∈
        DdR (P.PD K) (matRepL (Ly.L kc.1) (repL (Ly.L kc.1) (Ly.rep kc.1) (Ly.rep_mem kc.1))) :=
    fun kc x hx => rTensor_mem_DdR (P.PD K) _ _ _ (fun g v => colMap_equi Ly kc.1 kc.2 g v) x hx
  constructor
  · intro x hx
    rw [← hsum x]
    exact Submodule.sum_mem _ fun kc _ =>
      rTensor_mem_filV (P.PD K) (LL := ↥(Ly.L kc.1).1) _ _ _ ((fac kc.1).1 (hD kc x hx))
  · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    rw [← hsum x]
    refine Finset.sum_eq_zero fun kc _ => ?_
    have h3 : (colMap Ly kc.1 kc.2).rTensor P.R.BdR x ∈
        DdR (P.PD K) (matRepL (Ly.L kc.1) (repL (Ly.L kc.1) (Ly.rep kc.1) (Ly.rep_mem kc.1))) ⊓
          FilV (P.PD K) (LL := ↥(Ly.L kc.1).1) (V := Fin a → ↥(Ly.L kc.1).1) ((N : ℤ) + 1) :=
      Submodule.mem_inf.2 ⟨hD kc x hx1, rTensor_mem_filV (P.PD K) (LL := ℚ_[l]) _ _ _ hx2⟩
    rw [(fac kc.1).2] at h3
    rw [(Submodule.mem_bot _).1 h3, map_zero]
end GlobalTheory.LayerJumps
