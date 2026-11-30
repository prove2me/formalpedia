-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.oddCase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:57.769965+00:00
-- url     : https://prove2.me/submissions/01686ec2-9e38-4576-9e0c-3657b57621a9

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_f9.hex_8a.Thm_Formalism_L2_Th1_E_TransW_Sim_gaussOne
import Theorems.hex_08.hex_c4.Thm_Formalism_L2_Th1_E_TransW_gaussOne_of_oneUnit
import Theorems.hex_eb.hex_7e.Thm_Formalism_L2_Th1_E_TransW_inW_const_mul
import Theorems.hex_f9.hex_c3.Thm_Formalism_L2_Th1_E_TransW_gW_gauss
import Theorems.hex_8d.hex_90.Thm_Formalism_L2_Th1_E_TransW_gW_eq
import Theorems.hex_5a.hex_43.Thm_Formalism_L2_Th1_E_TransW_eW_eq
import Theorems.hex_25.hex_38.Thm_Formalism_L2_Th1_E_TransW_hW_sim
import Theorems.hex_69.hex_d0.Thm_Formalism_L2_Th1_E_AnalyticTransW_of
import Theorems.hex_99.hex_02.Thm_Formalism_L2_Th1_E_TransW_half_mem
import Theorems.hex_58.hex_88.Thm_Formalism_L2_Th1_E_TransW_two_mem
import Theorems.hex_de.hex_42.Thm_Formalism_ELL_VeluCoordinateMaps_two_mem
import Theorems.hex_a7.hex_38.Thm_Formalism_ELL_WeierstrassChordSeries_two_mem
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_11.hex_ab.Thm_Formalism_L2_Th1_E_AnaSysW_fExp_cancel
import Theorems.hex_0c.hex_02.Thm_Formalism_L2_Th1_E_AnaSys_fExp_cancel
import Theorems.hex_7c.hex_07.Thm_Formalism_L2_Th1_E_Ser_gaussMul
import Theorems.hex_2b.hex_d6.Thm_Formalism_L2_Th1_E_Tor_gaussOne_C_mul
import Theorems.hex_da.hex_da.Thm_Formalism_L2_Th1_E_gaussMul
import Theorems.hex_99.hex_a5.Thm_Formalism_L2_Th1_E_intRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open TransW
open Formalism.L2.Th1.E.TransW
variable {l : ℕ} [Fact l.Prime] {L : PeriodPair} {ι : ℂ ≃+* ℂ_[l]} {W : WeierstrassCurve ℂ_[l]}
open Classical
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution (hS : AnalyticSysW) (hA : PtWAdd) (hZ : PtWZero) (hU : Unif l L ι W) (hW : IntCurve W)
    (hl2 : l ≠ 2) (ω₀ : ℂ) (hω : ω₀ ∈ L.lattice) (hω2 : ω₀ / 2 ∉ L.lattice)
    (hOne : OneUnit (inW l ι W (th0 L (ω₀ / 2)))) (s : ℂ) (N : ℕ) (hN : 0 < N) (hlN : ¬ l ∣ N)
    (hNs : (N : ℂ) * s ∈ L.lattice) : GaussOne (TransW.hW l L ι W (ω₀ / 2) s) := by
  obtain ⟨-, -, -, -, -, -, oMul, -, oInv, -⟩ := intRules ℂ_[l]
  have hl2' : ¬ l ∣ 2 := fun h => hl2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
  have h2t : ((2 : ℕ) : ℂ) * (ω₀ / 2) ∈ L.lattice := by simpa using half_mem hω 1
  obtain ⟨hc1, hOne'⟩ := AnalyticTransW_of hS hA hZ l L ι W hU hW (ω₀ / 2) 2 (by norm_num) hl2' h2t hω2
  have hth : th0 L (ω₀ / 2) =
      fun z => (opU L (ω₀ / 2) (sgStar L) 0)⁻¹ * opU L (ω₀ / 2) (sgStar L) z := by
    funext z
    rw [th0, div_eq_inv_mul]
  have hin : inW l ι W (th0 L (ω₀ / 2)) =
      C (ι (opU L (ω₀ / 2) (sgStar L) 0))⁻¹ * eW l L ι W (ω₀ / 2) := by
    rw [hth, inW_const_mul, map_inv₀]
    rfl
  have e1 : C (ι (opU L (ω₀ / 2) (sgStar L) 0))⁻¹ * gW l L ι W (ω₀ / 2) =
      fExp (phW l L ι W) * inW l ι W (th0 L (ω₀ / 2)) := by
    rw [hin, gW_eq]
    ring
  rw [e1] at hOne'
  have hcc : constantCoeff (inW l ι W (th0 L (ω₀ / 2))) ≠ 0 := by
    rw [hOne.1]
    exact one_ne_zero
  have hinv : OneUnit (inW l ι W (th0 L (ω₀ / 2)))⁻¹ :=
    oInv _ _ hOne (PowerSeries.mul_inv_cancel _ hcc)
  have hE : OneUnit (fExp (phW l L ι W)) := by
    have := oMul _ _ hOne' hinv
    rwa [mul_assoc, PowerSeries.mul_inv_cancel _ hcc, mul_one] at this
  have hE' : OneUnit (fExp (-(phW l L ι W))) := oInv _ _ hE (AnaSysW.fExp_cancel l L ι W)
  have hN2 : ¬ l ∣ 2 * N := fun h => ((Nat.Prime.dvd_mul Fact.out).1 h).elim hl2' hlN
  have m3 : ((2 * N : ℕ) : ℂ) * (s + ω₀ / 2) ∈ L.lattice := by
    rw [mul_add]
    exact add_mem (two_mem hNs) (half_mem hω N)
  refine (hW_sim l L ι W (ω₀ / 2) s (2 * N) (by omega) (two_mem hNs) (half_mem hω N) hω2).gaussOne ?_
  refine Tor.gaussOne_C_mul (by rw [norm_inv, hc1, inv_one]) ?_
  rw [eW_eq]
  exact gaussMul ℂ_[l] _ _ (gaussOne_of_oneUnit hE') (gW_gauss hS hA hZ hU hW _ (2 * N) hN2 m3)
end Formalism.L2.Th1.E.TransW
