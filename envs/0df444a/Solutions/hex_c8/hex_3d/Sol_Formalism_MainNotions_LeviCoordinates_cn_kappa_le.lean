-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_kappa_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:40:59.639819+00:00
-- url     : https://prove2.me/submissions/40f28536-0514-4c47-9341-a1a1c07f3cfc

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Theorems.hex_91.hex_4e.Thm_Formalism_MainNotions_LeviCoordinates_cn_kappa_num
import Theorems.hex_f0.hex_e4.Thm_Formalism_MainNotions_LeviCoordinates_cn_one_lt_rd
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (Cv Cres : ℝ) (hCv : 1 ≤ Cv) : ∃ n₁ : ℕ, ∀ (X : CData) (S : CSize X) (n₀ : ℕ) (A : ℝ), n₁ ≤ X.I.n →
    X.HypB n₀ A → S.KappaVol Cv → cn_ResBound X Cres → ∀ (J : ℕ) (c : Composition J), 1 ≤ J → J ≤ X.qq →
    S.kap J c ≤ Real.exp (-(1 / 8 * (J : ℝ) * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) := by
  obtain ⟨n₁, h⟩ := cn_kappa_num Cv Cres hCv
  refine ⟨max n₁ 4, fun X S n₀ A hn hX hK hR J c hJ1 hJq => ?_⟩
  obtain ⟨-, hq2⟩ := X.qq_spec hX
  have hn4 : 4 ≤ X.I.n := le_trans (le_max_right _ _) hn
  have h2q : 2 * X.qq ≤ X.I.n := by
    by_cases h : X.qq ≤ 1
    · omega
    · nlinarith
  have hpq : X.I.n - X.qq + X.qq = X.I.n := by omega
  have := h c.length (X.I.n - X.qq) X.qq (X.I.n - 2 * J) X.I.f c.blocksFun X.I.rd (cn_res X)
    (by rw [hpq]; exact le_trans (le_max_left _ _) hn) (by omega) (by rw [hpq]; exact hq2) c.one_le_blocksFun
    (c.length_pos_of_pos hJ1) (by rw [c.sum_blocksFun]; exact hJq) (by rw [c.sum_blocksFun]; omega) (one_le_autInst_f X.I)
    (cn_one_lt_rd X.I) (by rw [hpq]; exact hX.1.2.2.2.1) (NumberField.dedekindZeta_residue_pos _).le hR
  rw [c.sum_blocksFun, hpq] at this
  exact le_trans (hK J c hJ1 hJq) this
end Formalism.MainNotions.LeviCoordinates
