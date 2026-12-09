-- Prove2me | solution 1 for Renaud2019.Parisian.proposition1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:50:56.27571+00:00
-- url     : https://prove2.me/submissions/7bd64bc9-8eae-4a5b-9dcf-fb2d2ed042db

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
import Theorems.hex_f0.hex_6d.Thm_Renaud2019_Parisian_second_scale_identities
import Theorems.hex_f3.hex_8c.Thm_Renaud2019_Parisian_parisian_exit
import Theorems.hex_ed.hex_bf.Thm_Renaud2019_Parisian_Bridges_parisianBarrierAdmissible
import Theorems.hex_a5.hex_64.Thm_Renaud2019_Parisian_Bridges_positiveDiagonalBarrierValue
import Theorems.hex_99.hex_af.Thm_Renaud2019_Parisian_Bridges_diagonalBarrierValueAtZero
import Theorems.hex_0b.hex_f3.Thm_Renaud2019_Parisian_Bridges_barrierValuesFromDiagonal
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    ∀ b x : ℝ, 0 ≤ b →
      IsParisianPolicy L x (barrierStrategy L x b) ∧
      actualBarrierValue L p q b x = ENNReal.ofReal (barrierProfile L p q W b x) := by
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  have hS := second_scale_identities L hL p q hp hq W hW
  obtain ⟨_,_,_,_,_,hD,_,hZcont,_,hZ,hg⟩ := hS
  have hE := parisian_exit L hL p q hp hq W hW
  have hpB (x b : ℝ) (hb : 0 ≤ b) := Bridges.parisianBarrierAdmissible L x b hb
  have hPos (b : ℝ) (hb : 0 < b) :
      occupationPolicyValue L p q b (barrierStrategy L b b) = ENNReal.ofReal (Z b/g b) :=
    Bridges.positiveDiagonalBarrierValue L hL p q b hp.le hq hb (hpB b b hb.le)
      Z hZ (g b) (hg b hb.le) (hD b hb).1 hE
  have hgR : ContinuousWithinAt g (Ici 0) 0 :=
    (continuousWithinAt_const.mul hZcont.continuousAt.continuousWithinAt).sub
      (continuousWithinAt_const.mul (hW.2.2.1 0 (show (0:ℝ) ∈ Ici (0:ℝ) from mem_Ici.mpr le_rfl)))
  have h0 := Bridges.diagonalBarrierValueAtZero L p q hp.le (fun b hb => hpB b b hb)
    Z g hZcont hgR (hg 0 le_rfl).ne' hPos
  intro b x hb
  have hDiag : occupationPolicyValue L p q b (barrierStrategy L b b) = ENNReal.ofReal (Z b/g b) :=
    hb.eq_or_lt.elim (fun h => h ▸ h0) (hPos b)
  refine ⟨hpB x b hb, ?_⟩
  rw [actualBarrierValue,(occupation_discount L hL p q hp hq).2 x _ (hpB x b hb)]
  exact Bridges.barrierValuesFromDiagonal L hL p q x b hp.le hq hb (hpB x b hb) (hpB b b hb)
    Z hZ (g b) (hg b hb) hE hDiag
