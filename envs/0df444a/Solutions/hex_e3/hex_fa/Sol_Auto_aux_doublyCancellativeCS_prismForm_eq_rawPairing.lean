-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCS_prismForm_eq_rawPairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:38.932318+00:00
-- url     : https://prove2.me/submissions/b5d1107f-fd20-491a-aba0-d6d648ee58b7

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_e7.hex_06.Thm_Auto_aux_measurable_doublyCancellativeCSOriginalIntegrand
public import Theorems.hex_50.hex_be.Thm_Auto_aux_doublyCancellativeCS_prismForm_expand_original
public import Theorems.hex_7a.hex_dc.Thm_Auto_aux_doublyCancellativeCS_originalIntegral_eq_rawBaseIntegral
public import Theorems.hex_7a.hex_78.Thm_Auto_aux_doublyCancellativeCS_rawBaseIntegral_eq_rawSourceIntegral
public import Theorems.hex_f1.hex_1f.Thm_Auto_aux_doublyCancellativeCS_rawSourceIntegral_eq_rawPairing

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
    (k J : ℕ) (rho : Fin J → KKernel (k + 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    prismBrascampLiebForm (k + 1 + 1) (k + 1) (by omega) (by omega)
      (doublyCancellativeKernel (k + 1 + 1) J rho phi) (fun i x => F i x) =
      ∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p *
          aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
            (phi j) F p * aux_doublyCancellativeCSRawB k (phi j) F p := by
  rw [aux_doublyCancellativeCS_prismForm_expand_original k J rho phi hrho hphi F]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∫ p : aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1),
      aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
        (by omega) (by omega) (rho j) (phi j) F p) =
        ∫ p : aux_doublyCancellativeCSRawBaseSpace k × ℝ,
          aux_doublyCancellativeCSRawBaseIntegrand k (rho j) (phi j) F p :=
      aux_doublyCancellativeCS_originalIntegral_eq_rawBaseIntegral k (rho j) (phi j) F
        (aux_measurable_doublyCancellativeCSOriginalIntegrand
          (k + 1 + 1) (k + 1) (by omega) (by omega) (rho j) (hrho j)
            (phi j) (hphi j) F).aestronglyMeasurable
    _ = ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ,
        aux_doublyCancellativeCSRawSourceIntegrand k (rho j) (phi j) F p :=
      aux_doublyCancellativeCS_rawBaseIntegral_eq_rawSourceIntegral k (rho j) (hrho j)
        (phi j) (hphi j) F
    _ = ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p *
          aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
            (phi j) F p * aux_doublyCancellativeCSRawB k (phi j) F p :=
      aux_doublyCancellativeCS_rawSourceIntegral_eq_rawPairing k (rho j) (hrho j)
        (phi j) (hphi j) F
end Auto
