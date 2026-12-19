-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_iotaB_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:58:30.189032+00:00
-- url     : https://prove2.me/submissions/5d4d1428-57db-4369-b600-fab245cbb934

import Mathlib
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Theorems.hex_21.hex_f5.Thm_GroundTheory_PAdicHodge_ACris_algClToBdRField_apply
import Theorems.hex_62.hex_a8.Thm_GroundTheory_PAdicHodge_ACris_algClToBdRField_injective
import Theorems.hex_bd.hex_7a.Thm_GroundTheory_PAdicHodge_ACris_bCris_fixed_mem_maxUnramified
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_d3.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_galB
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_fe.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_mem_algClInBCrisPlus
import Theorems.hex_ec.hex_72.Thm_GroundTheory_PAdicHodge_ACris_unramifiedClosure_le
import Theorems.hex_73.hex_55.Thm_GroundTheory_PAdicHodge_gal_smul_algClToBdR
import Theorems.hex_e5.hex_af.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bDeRham


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {β : PadicAlgCl p} :
    (∃ x : BCris hε, iotaB hε hζ x = algClToBdRField p β) ↔ β ∈ unramifiedClosure p := by
  constructor
  · rintro ⟨x, hx⟩
    let L : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.adjoin ℚ_[p] {β}
    haveI : FiniteDimensional ℚ_[p] L :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral β)
    have hβL : β ∈ L := IntermediateField.subset_adjoin ℚ_[p] {β} (Set.mem_singleton β)
    have hfix : ∀ σ : Gal(PadicAlgCl p/L), galB hε σ x = x := fun σ => by
      have hσ : σ β = β := σ.commutes ⟨β, hβL⟩
      apply iotaB_injective hε hζ
      calc iotaB hε hζ (galB hε σ x) = σ • iotaB hε hζ x := iotaB_galB hε hζ σ x
        _ = σ • algClToBdRField p β := by rw [hx]
        _ = algClToBdRField p β := by
          rw [algClToBdRField_apply, gal_smul_algebraMap_bDeRham, gal_smul_algClToBdR, hσ]
        _ = iotaB hε hζ x := hx.symm
    obtain ⟨k, hk, hxk⟩ := bCris_fixed_mem_maxUnramified hε hζ x hfix
    have hβk : β = k := algClToBdRField_injective (hx.symm.trans hxk)
    exact hβk ▸ hk.2
  · intro hβ
    obtain ⟨y, hy⟩ := (mem_algClInBCrisPlus (p := p)).1 (unramifiedClosure_le hβ)
    exact ⟨algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) y,
      (iotaB_algebraMap hε hζ y).trans (congrArg _ hy)⟩
end GroundTheory.PAdicHodge.ACris
