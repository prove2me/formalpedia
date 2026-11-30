-- Prove2me | solution 1 for Auto.aux_memLp_doublyCancellativeCSRawB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:03.187118+00:00
-- url     : https://prove2.me/submissions/50267a04-28cf-4fd9-ae9a-83338d235da9

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c5.hex_ca.Thm_Auto_aux_memLp_singlyCancellativeCSRawA
public import Theorems.hex_49.hex_6c.Thm_Auto_aux_measurePreserving_doublyCancellativeCSPairingSwap
public import Theorems.hex_1b.hex_97.Thm_Auto_aux_doublyCancellativeCSRawB_eq_swappedRawA
public import Theorems.hex_7f.hex_d0.Thm_Auto_aux_doublyCancellativeCSRawR_swap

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
    (k : ℕ) (rho : KKernel (k + 1)) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    MemLp (fun p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) =>
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
        aux_doublyCancellativeCSRawB k phi F p) 2 volume := by
  let G : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) → ℝ := fun p =>
    Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
      aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi
        (fun i => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
          (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i)) p
  have hG : MemLp G 2 volume := by
    dsimp [G]
    exact aux_memLp_singlyCancellativeCSRawA (k + 1) 0 (by omega) rho hrho phi hphi
      (fun i => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
        (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i))
  have hcomp := hG.comp_measurePreserving
    (aux_measurePreserving_doublyCancellativeCSPairingSwap k)
  convert hcomp using 1
  funext p
  unfold Function.comp G
  rw [aux_doublyCancellativeCSRawB_eq_swappedRawA,
    aux_doublyCancellativeCSRawR_swap]
end Auto
