-- Prove2me | solution 1 for DirichletBridge.strict_polya_variational_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:24:28.998307+00:00
-- url     : https://prove2.me/submissions/4459a920-ccf4-4eed-91fd-cad2878cf1a6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_2f.hex_67.Thm_DirichletBridge_count_strict_of_growth
public import Theorems.hex_80.hex_11.Thm_DirichletBridge_variationalEigenvalue_mono
public import Theorems.hex_45.hex_22.Thm_DirichletBridge_strict_polya_real

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hsc : SimplyConnectedSpace Ω) (E : ℝ) (hE : 0 < E) :
    (variationalCountingFunction Ω E : ℝ) < (volume Ω).toReal * E / (4 * π) := by
  have ha : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hopen.measure_pos volume hne, hbdd.measure_lt_top⟩
  apply (lt_div_iff₀ (by positivity : 0 < 4 * π)).2
  have h := count_strict_of_growth (variationalEigenvalue Ω)
    (variationalEigenvalue_mono hopen hne) ha (by positivity)
    (strict_polya_real Ω hopen hne hbdd hsc) hE
  simpa [variationalCountingFunction, mul_comm] using h
end DirichletBridge
