-- Prove2me | solution 1 for Auto.aux_memLp_singlyCancellativeCSRawB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:57.507965+00:00
-- url     : https://prove2.me/submissions/282d68c7-2b53-4ffa-adc4-eb3bd93e1637

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_18.hex_8c.Thm_Auto_aux_integrable_singlyCancellativeB2OriginalIntegrand
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k J : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (hrho : ∀ j, MemW0 (rho j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) (j : Fin J) :
    MemLp (fun p : aux_singlyCancellativeCSPairingSpace n k =>
      Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
        aux_singlyCancellativeCSRawB n k hk hkn.le F p) 2 volume := by
  let i0 : Fin n := ⟨k - 1, by omega⟩
  have hpointCont (h : Fin k → Fin 2) : Continuous
      (fun p : aux_singlyCancellativeCSPairingSpace n k =>
        concatVector n k hkn.le (cubeCorner p.1 h) p.2.2) := by
    apply continuous_pi
    intro i
    unfold concatVector
    split_ifs with hi
    · unfold cubeCorner
      split_ifs <;> fun_prop
    · fun_prop
  have hBCont : Continuous (aux_singlyCancellativeCSRawB n k hk hkn.le F) := by
    unfold aux_singlyCancellativeCSRawB aux_singlyCancellativeBProduct
    apply continuous_finsetProd Finset.univ
    intro h _
    exact (F (prismIndex hk hkn.le (0 : Fin (n - k + 1)))).continuous.comp
      (hpointCont h)
  have hargCont : Continuous
      (fun p : aux_singlyCancellativeCSPairingSpace n k =>
        (p.1.2 - p.1.1, coordinateSum p.1.1 + p.2.1 + coordinateSum p.2.2)) := by
    have hu : Continuous (fun p : aux_singlyCancellativeCSPairingSpace n k =>
        p.1.2 - p.1.1) :=
      (continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)
    have hs : Continuous (fun p : aux_singlyCancellativeCSPairingSpace n k =>
        coordinateSum p.1.1 + p.2.1 + coordinateSum p.2.2) :=
      (((aux_continuous_coordinateSum k).comp (continuous_fst.comp continuous_fst)).add
        (continuous_fst.comp continuous_snd)).add
        ((aux_continuous_coordinateSum (n - k)).comp (continuous_snd.comp continuous_snd))
    exact hu.prodMk hs
  have hRCont : Continuous (aux_singlyCancellativeCSRawR n k (rho j)) := by
    unfold aux_singlyCancellativeCSRawR
    exact (hrho j).aux_continuous.comp hargCont
  have hfMeas : AEStronglyMeasurable
      (fun p : aux_singlyCancellativeCSPairingSpace n k =>
        Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
          aux_singlyCancellativeCSRawB n k hk hkn.le F p) volume :=
    ((hRCont.abs.sqrt).mul hBCont).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hfMeas).2 ?_
  have hInt := aux_integrable_singlyCancellativeB2OriginalIntegrand n k hk hkn
    (rho j) (hrho j) (F i0)
  let G : aux_singlyCancellativeCSPairingSpace n k → ℝ := fun p =>
    aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le (rho j) (F i0) p
  have hG : Integrable G := by
    dsimp [G]
    exact hInt
  have hEq : (fun p : aux_singlyCancellativeCSPairingSpace n k =>
      (Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
        aux_singlyCancellativeCSRawB n k hk hkn.le F p) ^ 2) = G := by
    funext p
    have hidx : prismIndex hk hkn.le (0 : Fin (n - k + 1)) = i0 := by
      apply Fin.ext
      simp [prismIndex, i0]
    dsimp [G]
    unfold aux_singlyCancellativeCSRawR aux_singlyCancellativeCSRawB
      aux_singlyCancellativeBProduct aux_singlyCancellativeB2OriginalIntegrand
    rw [hidx, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  rw [hEq]
  exact hG
end Auto
