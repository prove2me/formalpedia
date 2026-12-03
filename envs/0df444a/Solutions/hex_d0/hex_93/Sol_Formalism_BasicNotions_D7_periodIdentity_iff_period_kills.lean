-- Prove2me | solution 1 for Formalism.BasicNotions.D7.periodIdentity_iff_period_kills
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:07:00.005078+00:00
-- url     : https://prove2.me/submissions/7bb94707-933e-4593-bd99-4fca75929f53

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions

private theorem sec_on_qspace {R : Ranks} (X : Rows.Data R) (μ : X.Tup)
    (q : X.Qsp μ) : X.sec μ (X.iota μ q) = (q : X.Amb μ) := by
  let e : X.Qsp μ ≃ₗ[ℂ] LinearMap.range (X.iotaQ μ) :=
    LinearEquiv.ofInjective (X.iotaQ μ) (X.iotaQ_inj μ)
  change ((e.symm ((LinearMap.range (X.iotaQ μ)).orthogonalProjectionOnto
    ((e q : LinearMap.range (X.iotaQ μ)) : X.EE))) : X.Amb μ) = (q : X.Amb μ)
  simp only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    LinearEquiv.symm_apply_apply]

private theorem perCol_add_at_base (D : D7) (u : D.what₂.Word) (φ : D.what₂.Mu u)
    (a b : D.what₂.Amb D.what₂.mu0) :
    D.what₂.perCol u D.what₂.mu0 φ (a + b) =
      D.what₂.perCol u D.what₂.mu0 φ a + D.what₂.perCol u D.what₂.mu0 φ b := by
  simp only [D.perCol_base_eq_PtilCol, PeriodMap.PtilCol, PeriodMap.Ptil, map_add]

theorem solution (D : D7) (h : Rows.BuDefQ D.what₂) :
    Rows.PeriodIdentityOnDegreeZero D.what₂ ↔ Rows.PerKillsU D.what₂ := by
  classical
  constructor
  · intro hperiod u φ F hF
    change F ∈ D.what₂.V0 D.what₂.mu0 ∧ D.what₂.iota D.what₂.mu0 F = 0 at hF
    rw [hperiod u φ F hF.1, hF.2]
    exact (D.Bu_linR u φ).map_zero
  · intro hkills u φ F hF
    obtain ⟨a, ha, b, hb, hFab⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := D.what₂.Usp D.what₂.mu0) F
    have haV : a ∈ D.what₂.V0 D.what₂.mu0 := ha.1
    have hai : D.what₂.iota D.what₂.mu0 a = 0 := ha.2
    have hbV : b ∈ D.what₂.V0 D.what₂.mu0 := by
      have hsub : F - a = b := by rw [hFab]; abel
      rw [← hsub]
      exact (D.what₂.V0 D.what₂.mu0).sub_mem hF haV
    let q : D.what₂.Qsp D.what₂.mu0 := ⟨b, hbV, hb⟩
    have hbi : D.what₂.iota D.what₂.mu0 F = D.what₂.iota D.what₂.mu0 b := by
      rw [hFab, map_add, hai, zero_add]
    have hsec : D.what₂.sec D.what₂.mu0 (D.what₂.iota D.what₂.mu0 F) = b := by
      rw [hbi]
      exact sec_on_qspace D.what₂ D.what₂.mu0 q
    rw [h u φ (D.what₂.iota D.what₂.mu0 F), hsec]
    rw [hFab, perCol_add_at_base, hkills u φ a ha, zero_add]

end
