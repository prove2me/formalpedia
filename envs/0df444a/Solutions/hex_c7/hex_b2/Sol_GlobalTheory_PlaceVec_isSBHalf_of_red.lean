-- Prove2me | solution 1 for GlobalTheory.PlaceVec.isSBHalf_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T13:48:54.333064+00:00
-- url     : https://prove2.me/submissions/0b31d786-7c9f-4104-9ca5-7cb6320ac349

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Theorems.hex_e2.hex_14.Thm_GlobalTheory_PlaceVec_isIntM_nsmul
import Theorems.hex_0a.hex_7d.Thm_GlobalTheory_PlaceVec_map_toEAf_nsmul
import Theorems.hex_e4.hex_c5.Thm_GlobalTheory_PlaceVec_exists_nsmul_latO_int
import Theorems.hex_1a.hex_6d.Thm_GlobalTheory_PlaceVec_exists_nsmul_int_mem_latO
import Theorems.hex_c7.hex_b4.Thm_GlobalTheory_PlaceVec_half_infPart
import Theorems.hex_77.hex_53.Thm_GlobalTheory_PlaceVec_exists_nat_mem_places
import Theorems.hex_bf.hex_66.Thm_GlobalTheory_PlaceVec_redM_add_nsmul
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.PlaceVec
open GlobalTheory.PlaceModel GlobalTheory.AdelicLatMove
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
open Classical
namespace GlobalTheory.PlaceVec
theorem _root_.solution (hS : Submodule.IsLattice D.host.E ΛS) (hT : Submodule.IsLattice D.host.E ΛT) {a : AE D}
    (hinf : infPart D a = 0) {b c : ℕ} (G : WO S T → Matrix (Fin b) (Fin c) (EAf D))
    (hG : ∀ x y, G (x + y) = G x + G y)
    (hup : ∃ k : ℕ, 0 < k ∧ ∀ x : WO S T, IsIntM (x.map (toEAf D)) → IsIntM (k • G x))
    (hdown : ∃ k : ℕ, 0 < k ∧ ∀ x : WO S T, IsIntM (G x) → IsIntM (k • x.map (toEAf D)))
    (P : Finset (Formalism.L2.DIV.Pl D.host.E))
    (ω : (∀ PP : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin b) (Fin c) (Formalism.L2.DIV.kP PP)) → ℂ)
    (hω : ∀ y y', (∀ PP ∈ P, y PP = y' PP) → ω y = ω y') :
    IsSBHalf a (latO S T ΛS ΛT fun _ => True)
      fun x => if IsHalf a x ∧ IsIntM (G x) then ω (fun PP => redM PP (G x)) else 0 := by
  obtain ⟨k₁, hk₁, h₁⟩ := hup
  obtain ⟨k₂, hk₂, h₂⟩ := hdown
  obtain ⟨k₃, hk₃, h₃⟩ := exists_nsmul_latO_int (S := S) (T := T) hS.fg hT.fg
  obtain ⟨k₄, hk₄, h₄⟩ := exists_nsmul_int_mem_latO hS hT
  obtain ⟨n, hn, hP⟩ := exists_nat_mem_places P
  have hGn : ∀ (k : ℕ) x, G (k • x) = k • G x := fun k x => (AddMonoidHom.mk' G hG).map_nsmul k x
  have hne : ∀ t : WO S T, (if IsHalf a t ∧ IsIntM (G t) then ω (fun PP => redM PP (G t)) else 0) ≠ 0 →
      IsHalf a t ∧ IsIntM (G t) := fun t ht => by
    by_contra h
    exact ht (if_neg h)
  refine ⟨fun t ht => (hne t ht).1, n * (k₄ * k₂) * (k₁ * k₃), by positivity, fun u hu hu' t => ?_, fun t ht => ?_⟩
  · have hi : IsIntM ((k₄ * k₂) • k₁ • G (k₃ • u)) := isIntM_nsmul (h₁ _ (by rw [map_toEAf_nsmul]; exact h₃ u hu)) _
    have e : G (t + (n * (k₄ * k₂) * (k₁ * k₃)) • u) = G t + n • (k₄ * k₂) • k₁ • G (k₃ • u) := by
      rw [hG, hGn, hGn, smul_smul, smul_smul, smul_smul, mul_assoc (n * _)]
    have hh : IsHalf a (t + (n * (k₄ * k₂) * (k₁ * k₃)) • u) ↔ IsHalf a t := by
      rw [isHalf_iff, isHalf_iff]
      exact add_mem_cancel_right (nsmul_mem ((isHalf_iff S T).1 hu') _)
    have hI : IsIntM (G t + n • (k₄ * k₂) • k₁ • G (k₃ • u)) ↔ IsIntM (G t) :=
      forall_congr' fun i => forall_congr' fun j => add_mem_cancel_right (isIntM_nsmul hi n i j)
    beta_reduce
    rw [e]
    by_cases ht : IsHalf a t ∧ IsIntM (G t)
    · rw [if_pos ht, if_pos ⟨hh.2 ht.1, hI.2 ht.2⟩]
      exact hω _ _ fun PP hPP => redM_add_nsmul PP (hP PP hPP) ht.2 hi
    · rw [if_neg ht, if_neg fun h => ht ⟨hh.1 h.1, hI.1 h.2⟩]
  · obtain ⟨h1, h2⟩ := hne t ht
    have := h₄ (k₂ • t) (half_infPart hinf (nsmul_mem ((isHalf_iff S T).1 h1) _))
      (by rw [map_toEAf_nsmul]; exact h₂ t h2)
    rw [show n * (k₄ * k₂) * (k₁ * k₃) = n * (k₁ * k₃) * (k₄ * k₂) by ring, mul_smul, mul_smul k₄]
    exact nsmul_mem this _
end GlobalTheory.PlaceVec
