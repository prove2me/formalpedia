-- Prove2me | solution 1 for Formalism.L2.SG.Pf.modGAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:00:44.94598+00:00
-- url     : https://prove2.me/submissions/0a7bcebe-11d2-4f16-9519-4b6c03e89898

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_ea.hex_c7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_KeyLemmaStatement
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Theorems.hex_70.hex_81.Thm_Formalism_L2_SG_Pf_LatDictK_nat_split
import Theorems.hex_ef.hex_ea.Thm_Formalism_L2_SG_Pf_LatDictK_mem_of_loc
import Theorems.hex_95.hex_fe.Thm_Formalism_L2_SG_Pf_LatDictK_crd_nsmul
import Theorems.hex_c2.hex_1d.Thm_Formalism_L2_SG_Pf_LatDictK_incl_nsmul
import Theorems.hex_6a.hex_e8.Thm_PIW_AdelClassFin_lattice_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open LatDictK
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.L2.SG.NormCut.ModGAt X := by
  intro g1 Λ hΛ v hv
  have hg : X.B.g = gS D := X.g_eq
  obtain ⟨m, hm0, hm⟩ := PIW.AdelClassFin.lattice_denominator X.B.I (X.B.I.fmat g1⁻¹ *ᵥ incl X.B.I (X.crd v))
  have hmv : m • v ∈ Λ := by
    rw [hΛ, crd_nsmul, incl_nsmul, mulVec_smul]
    exact hm
  obtain ⟨c, d, hmcd, hcop, hdg⟩ := nat_split X.B.g m hm0
  have hcv : c • v ∈ Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ := by
    apply mem_of_loc
    intro Q hQ
    by_cases hgQ : ((gS D : ℕ) : 𝓞 D.host.E) ∈ Q
    · have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (NumberField.RingOfIntegers.not_isField _)
      obtain ⟨s, hs, hsv⟩ := hv ⟨Q, hQ.isPrime, hQ0⟩ hgQ
      refine ⟨s, hs, ?_⟩
      rw [smul_comm]
      exact Submodule.smul_of_tower_mem _ c hsv
    · refine ⟨((gS D * d : ℕ) : 𝓞 D.host.E), fun hQd => ?_, ?_⟩
      · rw [Nat.cast_mul] at hQd
        rcases hQ.isPrime.mem_or_mem hQd with h1 | h1
        · exact hgQ h1
        · obtain ⟨k, hk⟩ := hdg
          have h2 : ((X.B.g ^ m : ℕ) : 𝓞 D.host.E) ∈ Q := by
            rw [hk, Nat.cast_mul]; exact Q.mul_mem_right _ h1
          rw [Nat.cast_pow, hg] at h2
          exact hgQ (hQ.isPrime.mem_of_pow_mem _ h2)
      · have e : ((gS D * d : ℕ) : 𝓞 D.host.E) • (c • v) = ((gS D : ℕ) : 𝓞 D.host.E) • (m • v) := by
          rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, hmcd]
          ring_nf
        rw [e]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hmv
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hcv
  obtain ⟨w, hw, hwv⟩ := hcv
  refine ⟨c, hcop, ?_⟩
  have e2 : (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.B.I.fmat g1⁻¹ *ᵥ incl X.B.I (X.crd v)) =
      (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (X.B.I.fmat g1⁻¹ *ᵥ incl X.B.I (X.crd w)) := by
    rw [← mulVec_smul, ← mulVec_smul, ← incl_nsmul, ← incl_nsmul, ← crd_nsmul, ← crd_nsmul, ← hwv,
      Nat.cast_smul_eq_nsmul, hg]
  rw [e2]
  exact Submodule.subset_span ⟨_, (hΛ w).1 hw, rfl⟩
end Formalism.L2.SG.Pf
