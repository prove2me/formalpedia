-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.pairLev_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:12:44.511628+00:00
-- url     : https://prove2.me/submissions/0d5b4678-c9cf-4cd1-bac4-4a63050be8e3

import Definitions.hex_47.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormSplit
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Definitions.hex_e8.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairLevStarMul
import Theorems.hex_18.hex_3e.Thm_Formalism_FourierDecayAlt_P5_HerA_pairLev_sum_left
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} {S : Type} [Fintype S] [DecidableEq S]
variable {μ : Measure (Mt k r)} {i : Fin (r + 1)} {U : Submodule ℂ (RadSp k r z z' π π')}
namespace Formalism.FourierDecayAlt.P5.HerA
theorem _root_.solution (hI : IntLevOn μ i U) {c : Fin r → ℂ} (hc : c ∈ OmX r) {ι : Type} (s : Finset ι)
    {Φ : RadSp k r z z' π π'} (hΦ : Φ ∈ U) (Ψ : ι → RadSp k r z z' π π') (hΨ : ∀ j, Ψ j ∈ U) :
    pairLev μ i Φ (∑ j ∈ s, Ψ j) c = ∑ j ∈ s, pairLev μ i Φ (Ψ j) c := by
  rw [pairLev_swap, pairLev_sum_left hI hc s Ψ hΨ hΦ, map_sum]
  exact Finset.sum_congr rfl fun j _ => (pairLev_swap (μ := μ) (i := i) (Ψ j) Φ c).symm
end Formalism.FourierDecayAlt.P5.HerA
