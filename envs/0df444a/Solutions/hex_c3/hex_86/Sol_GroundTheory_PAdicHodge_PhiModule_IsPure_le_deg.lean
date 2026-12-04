-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.IsPure.le_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:47:32.873483+00:00
-- url     : https://prove2.me/submissions/8b74b9e2-4034-4ef9-886b-acdc9ce0dd48

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_05.hex_e0.Thm_GroundTheory_PAdicHodge_PhiModule_restrict_smul_iterate
import Theorems.hex_c4.hex_35.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_isPhiModule
import Theorems.hex_7f.hex_36.Thm_GroundTheory_PAdicHodge_PhiModule_deg_twistIter
import Theorems.hex_0a.hex_ad.Thm_GroundTheory_PAdicHodge_FrobeniusLift_isGaussScaling
import Theorems.hex_ba.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_smul
import Theorems.hex_6e.hex_91.Thm_GroundTheory_PAdicHodge_PhiModule_IsEtale_isPhiModule
import Theorems.hex_ff.hex_e7.Thm_GroundTheory_PAdicHodge_PhiModule_deg_restrict_nonneg_of_isEtale
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_restrict
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow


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
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)
variable [Module.Free (Robba K) M] [Module.Finite (Robba K) M] {F}
namespace GroundTheory.PAdicHodge.PhiModule
namespace IsPure
theorem _root_.solution {Φ : M →ₛₗ[F.phi] M} {s : ℚ} (h : IsPure F Φ s) {N : Submodule (Robba K) M}
    (hN : IsStable Φ N) [Module.IsTorsionFree (Robba K) (M ⧸ N)] [Module.Free (Robba K) N]
    [Module.Finite (Robba K) N] :
    s * finrank (Robba K) N ≤ deg F.unitOrd (restrict Φ N hN) := by
  have hNphi := isPhiModule_restrict h.isPhiModule hN
  have hst : IsStable (twistIter F Φ s) N := (hN.iterate s.den).smul _
  have h0 := deg_restrict_nonneg_of_isEtale ((F.isGaussScaling).pow F.q_pos s.den)
    (pow_pos F.q_pos _) (F.gaussNorm_phi_pow_unit s.den) h hst
  rw [show Robba.unitOrd (F.phi ^ s.den) (F.gaussNorm_phi_pow_unit s.den) = F.unitOrdPow s.den from rfl]
    at h0
  have e : restrict (twistIter F Φ s) N hst = twistIter F (restrict Φ N hN) s :=
    restrict_smul_iterate hN s.den _
  rw [e, deg_twistIter hNphi] at h0
  have hd : (0 : ℚ) < s.den := by exact_mod_cast s.den_pos
  have h1 : (finrank (Robba K) N : ℚ) * s.num ≤ s.den * deg F.unitOrd (restrict Φ N hN) := by
    exact_mod_cast (by linarith)
  rw [← Rat.num_div_den s, div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith
end IsPure
end GroundTheory.PAdicHodge.PhiModule
