-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_phiB_eq_of_galB_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:58:41.363237+00:00
-- url     : https://prove2.me/submissions/b055d32a-aa8e-40c9-9abd-dd76e28366ae

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Theorems.hex_bd.hex_7a.Thm_GroundTheory_PAdicHodge_ACris_bCris_fixed_mem_maxUnramified
import Theorems.hex_f8.hex_ec.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap_padic
import Theorems.hex_67.hex_0e.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_09.hex_19.Thm_GroundTheory_PAdicHodge_ACris_phiB_galB
import Theorems.hex_fa.hex_4a.Thm_GroundTheory_PAdicHodge_exists_eq_p_mul_of_sub_eq
import Theorems.hex_7d.hex_61.Thm_GroundTheory_PAdicHodge_exists_iterate_eq_of_algebraic
import Theorems.hex_9c.hex_c5.Thm_P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Theorems.hex_f9.hex_04.Thm_GroundTheory_PAdicHodge_ACris_phi_periodT_eq_mul
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867

/- Private copy of GroundTheory.PAdicHodge.ACris.phiB_algebraMap with its own proof. -/
section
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
set_option maxHeartbeats 4000000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField K p]
variable {K p}
variable {ε : PreTilt (normInteger K) p}
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.phiB_algebraMap (hε : PreTilt.untilt ε = 1) (x : BCrisPlus K p) :
    phiB hε (algebraMap (BCrisPlus K p) (BCris hε) x) =
      algebraMap (BCrisPlus K p) (BCris hε) (phiPlus K p x) :=
  IsLocalization.lift_eq _ x
end GroundTheory.PAdicHodge.ACris
end
end

/- Private copy of GroundTheory.PAdicHodge.ACris.phiB_periodTCris with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.phiB_periodTCris : phiB hε (periodTCris hε) = (p : BCris hε) * periodTCris hε :=
  ((phiB_algebraMap hε _).trans
    (congrArg _ ((phiPlus_algebraMap _).trans (congrArg _ (phi_periodT_eq_mul hε))))).trans
    (by simp only [map_mul, map_natCast])
end GroundTheory.PAdicHodge.ACris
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 4000000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {ε : 𝒪♭}
    (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1)
    (c : Gal(PadicAlgCl p/K) → ℚ_[p]) {u : BCris hε}
    (hu : ∀ σ, galB hε σ u - u = algebraMap ℚ_[p] (BCris hε) (c σ) * periodTCris hε) :
    ∃ y : BCris hε, phiB hε y = (p : BCris hε) * y ∧
      ∀ σ, galB hε σ y - y = algebraMap ℚ_[p] (BCris hε) (c σ) * periodTCris hε := by
  have hper : ∀ μ : BCris hε, (∀ σ : Gal(PadicAlgCl p/K), galB hε σ μ = μ) →
      ∃ n d, 0 < d ∧ (phiB hε)^[n + d] μ = (phiB hε)^[n] μ := by
    intro μ hμ
    obtain ⟨k, -, hk⟩ := bCris_fixed_mem_maxUnramified hε hζ μ hμ
    let ιA : BCris hε →ₐ[ℚ_[p]] 𝔹dR :=
      { toRingHom := iotaB hε hζ, commutes' := iotaB_algebraMap_padic hε hζ }
    let φA : BCris hε →ₐ[ℚ_[p]] BCris hε :=
      { toRingHom := phiB hε, commutes' := phiB_algebraMap_padic' hε }
    have halg : IsAlgebraic ℚ_[p] (ιA μ) := by
      change IsAlgebraic ℚ_[p] (iotaB hε hζ μ)
      rw [hk]
      exact (Algebra.IsAlgebraic.isAlgebraic k).algHom
        ((IsScalarTower.toAlgHom ℚ_[p] 𝔹 𝔹dR).comp (algClToBdR p))
    exact exists_iterate_eq_of_algebraic ιA (iotaB_injective hε hζ) φA halg
  exact exists_eq_p_mul_of_sub_eq (phiB hε) (phiB_algebraMap_padic' hε)
    (fun σ : Gal(PadicAlgCl p/K) => galB hε σ) (fun σ q => galB_algebraMap_padic hε σ q)
    (fun σ x => (phiB_galB hε σ x).symm) (phiB_periodTCris hε) hper c hu
end GroundTheory.PAdicHodge.ACris
