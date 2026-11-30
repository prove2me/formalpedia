-- Prove2me | solution 1 for DiskNice.green_second
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:16.246857+00:00
-- url     : https://prove2.me/submissions/17b6eaca-170a-4193-94d9-1765f0bdbd71

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_a6.hex_8e.Thm_exists_bound_closedBall
public import Theorems.hex_66.hex_f4.Thm_integral_green_disk_dirichlet
public import Theorems.hex_c7.hex_c9.Thm_DiskNice_common
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_ce.hex_53.Thm_DiskNice_laplacian_continuousOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution (hw : DiskNice w) (hv : DiskNice v) :
    ∫ z in ball (0 : ℂ) 1, w z * Laplacian.laplacian v z =
      ∫ z in ball (0 : ℂ) 1, v z * Laplacian.laplacian w z := by
  obtain ⟨O, hO, hDO, hwO, hvO⟩ := hw.common hv
  obtain ⟨M, -, hM⟩ := exists_bound_closedBall hw.laplacian_continuousOn
  have h := integral_green_disk_dirichlet hO hDO (hwO.of_le (by norm_num))
    (hwO.mono (ball_subset_closedBall.trans hDO)) hvO (M := M)
    (fun z hz => hM z (ball_subset_closedBall hz)) hw.choose_spec.2.2.2 hv.choose_spec.2.2.2
  have i1 : IntegrableOn (fun z => w z * Laplacian.laplacian v z) (ball (0 : ℂ) 1) :=
    ((hw.continuousOn.mul hv.laplacian_continuousOn).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have i2 : IntegrableOn (fun z => v z * Laplacian.laplacian w z) (ball (0 : ℂ) 1) :=
    ((hv.continuousOn.mul hw.laplacian_continuousOn).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  rw [integral_sub i1 i2] at h
  linarith
end DiskNice
