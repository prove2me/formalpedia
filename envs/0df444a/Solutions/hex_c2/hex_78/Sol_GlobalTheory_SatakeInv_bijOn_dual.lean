-- Prove2me | solution 1 for GlobalTheory.SatakeInv.bijOn_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T13:05:15.280338+00:00
-- url     : https://prove2.me/submissions/028716e5-7c2f-4b63-a2ba-d75d01398578

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
import Theorems.hex_5a.hex_e5.Thm_GlobalTheory_SatakeInv_exists_glMap_std_eq
import Theorems.hex_3f.hex_4a.Thm_GlobalTheory_SatakeInv_glMap_tinv_std
import Theorems.hex_bb.hex_60.Thm_GlobalTheory_SatakeInv_dual_mem_subElem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
import Theorems.hex_20.hex_91.Thm_GlobalTheory_SatakeInv_glMap_eq_glMap_iff
import Theorems.hex_ff.hex_eb.Thm_GlobalTheory_SatakeInv_tinv_tinv
import Theorems.hex_2d.hex_e1.Thm_P2M_GlobalTheory_SatakeInv_tinv_scalGL__cb611a64cff3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_succ



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open GlobalTheory.LatHecke GlobalTheory.RowSatakeBound Matrix
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r : ℕ}
variable [Finite (IsLocalRing.ResidueField O)]
namespace GlobalTheory.SatakeInv
theorem _root_.solution [DecidableEq (GL (Fin r) K)] {k : ℕ} (hk : k ≤ r) (ϖ : O) (u : Kˣ)
    (hϖ : Irreducible ϖ) (hu : (u : K) = algebraMap O K ϖ) (s : Finset (GL (Fin r) K))
    (hs : Set.BijOn (fun g => glMap g (std O K r).1) s (Subtype.val '' subElem k (std O K r))) :
    Set.BijOn (fun g => glMap g (std O K r).1) (s.image fun g => scalGL u * tinv g)
      (Subtype.val '' subElem (r - k) (std O K r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hh
    obtain ⟨g, hg, rfl⟩ := hh
    obtain ⟨M, hM, hMe⟩ := hs.mapsTo (Finset.mem_coe.2 hg)
    have hM' : g • std O K r ∈ subElem k (std O K r) := by
      have : M = g • std O K r := Subtype.ext hMe
      rwa [← this]
    exact ⟨_, dual_mem_subElem hk ϖ u hϖ hu g hM', rfl⟩
  · intro h1 hh1 h2 hh2 e
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hh1 hh2
    obtain ⟨g1, hg1, rfl⟩ := hh1
    obtain ⟨g2, hg2, rfl⟩ := hh2
    simp only at e
    rw [glMap_eq_glMap_iff] at e
    have e1 : (scalGL u * tinv g1)⁻¹ * (scalGL u * tinv g2) = tinv (g1⁻¹ * g2) := by
      rw [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [e1] at e
    have e2 := glMap_tinv_std _ e
    rw [tinv_tinv, ← glMap_eq_glMap_iff] at e2
    rw [hs.injOn (Finset.mem_coe.2 hg1) (Finset.mem_coe.2 hg2) e2]
  · rintro _ ⟨M, hM, rfl⟩
    obtain ⟨h, hh⟩ := exists_glMap_std_eq O K r M
    have hMh : M = h • std O K r := Subtype.ext hh.symm
    have := dual_mem_subElem (Nat.sub_le r k) ϖ u hϖ hu h (hMh ▸ hM)
    rw [Nat.sub_sub_self hk] at this
    obtain ⟨g, hg, hge⟩ := hs.surjOn ⟨_, this, rfl⟩
    refine ⟨scalGL u * tinv g, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg), ?_⟩
    change glMap (scalGL u * tinv g) (std O K r).1 = M.1
    rw [← hh]
    change glMap g (std O K r).1 = glMap (scalGL u * tinv h) (std O K r).1 at hge
    rw [glMap_eq_glMap_iff] at hge ⊢
    have h4 := glMap_tinv_std _ hge
    have e2 : tinv (g⁻¹ * (scalGL u * tinv h)) = (scalGL u * tinv g)⁻¹ * h := by
      rw [map_mul, map_mul, map_inv, tinv_scalGL', tinv_tinv, _root_.mul_inv_rev, mul_assoc]
    rwa [e2] at h4
end GlobalTheory.SatakeInv
