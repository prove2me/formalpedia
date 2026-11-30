-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.Lagr.tateMap_dualHom_bidual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:12:14.467722+00:00
-- url     : https://prove2.me/submissions/fc58c644-c375-4834-bb62-1ec7269013c4

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Theorems.hex_86.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_pairing_dual_bidual
import Theorems.hex_d5.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_algebraMap_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_28.Thm_GlobalTheory_PDivGroup_pairing_flip_bijective
import Theorems.hex_e4.hex_2f.Thm_GlobalTheory_PDivGroup_pairing_tateMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.HT.Lagr
theorem _root_.solution (C : Type) [Field C] [Algebra O C] [IsIntegrallyClosedIn O C]
    [IsAlgClosed C] [CharZero C] [IsDomain O] [Algebra ℤ_[p] O] (hp : (p : O) ≠ 0)
    (G : PDivGroup p O) (lam : G ⟶ G.dual) (μ : (mu p O).Tate)
    (B : O ⊗[ℤ_[p]] G.Tate →ₗ[O] O ⊗[ℤ_[p]] G.Tate →ₗ[O] O)
    (hB : ∀ x y : G.Tate, ∃ a : ℤ_[p], pairing G O y (tateMap G G.dual O lam x) = a • μ ∧
      B (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap ℤ_[p] O a)
    (hskew : ∀ x y, B x y = - B y x) (t : G.Tate) :
    tateMap _ _ O (dualHom G G.dual lam) (tateMap G G.dual.dual O G.bidual.hom t) =
      - tateMap G G.dual O lam t := by
  refine (G.pairing_flip_bijective C).1 (LinearMap.ext fun y => ?_)
  change pairing G O y _ = pairing G O y _
  rw [← pairing_tateMap, pairing_dual_bidual, map_neg]
  obtain ⟨a, ha, hb⟩ := hB y t
  obtain ⟨a', ha', hb'⟩ := hB t y
  have h : a = - a' := algebraMap_injective hp (by rw [map_neg, ← hb, ← hb', hskew])
  rw [ha, ha', h, neg_smul]
end GlobalTheory.CompanionTheory.Ar.HT.Lagr
