-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.mem_fracBCris_of_mem_maxUnramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:58:42.60859+00:00
-- url     : https://prove2.me/submissions/0b988f99-a17f-4d52-8899-c6fb62f97e85

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Theorems.hex_31.hex_8b.Thm_GroundTheory_PAdicHodge_ACris_exists_bCrisPlus_fixed
import Theorems.hex_3a.hex_a9.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_8c.hex_72.Thm_GroundTheory_PAdicHodge_ACris_iotaB_mem_fracBCris
import Theorems.hex_73.hex_55.Thm_GroundTheory_PAdicHodge_gal_smul_algClToBdR
import Theorems.hex_e5.hex_af.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bDeRham
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000

section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
omit [FiniteDimensional ℚ_[p] K]
theorem exists_bCris_fixed {k : PadicAlgCl p} (hk : k ∈ maxUnramified p K) :
    ∃ x : BCris hε, (∀ σ : Gal(PadicAlgCl p/K), galB hε σ x = x) ∧
      iotaB hε hζ x = algebraMap 𝔹 𝔹dR (algClToBdR p k) := by
  obtain ⟨x, hx, hxk⟩ := exists_bCrisPlus_fixed hk
  refine ⟨algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) x, fun σ => ?_, ?_⟩
  · rw [galB_algebraMap]
    exact congrArg (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε)) (hx σ)
  · rw [iotaB_algebraMap, hxk]
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing TensorProduct Module
namespace GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
section Algebra
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
end Algebra
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing TensorProduct Module
namespace GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
section Algebra
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K}
end Algebra
end GroundTheory.PAdicHodge
end
end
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
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
theorem solution {k : PadicAlgCl p} (hk : k ∈ maxUnramified p K) :
    algClToBdRField p k ∈ fracBCris hε hζ ∧
      ∀ σ : Gal(PadicAlgCl p/K), σ • algClToBdRField p k = algClToBdRField p k := by
  obtain ⟨x, -, hx⟩ := exists_bCris_fixed hε hζ hk
  refine ⟨?_, fun σ => gal_smul_algebraMap_intermediateField_bDeRham σ (⟨k, hk.1⟩ : K)⟩
  have e : algClToBdRField p k = iotaB hε hζ x := hx.symm
  rw [e]
  exact iotaB_mem_fracBCris hε hζ x
