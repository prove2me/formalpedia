-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.lemma_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-08T03:36:53.424547+00:00
-- url     : https://prove2.me/submissions/abf30e35-8ee9-4058-918e-693cffbd2793
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Theorems.hex_e2.hex_c3.Thm_ConstOverheadCompile_Main_Supplement_taylor_register_cost
import Theorems.hex_fa.hex_1e.Thm_ConstOverheadCompile_Main_Supplement_prepare_taylor_heralded
import Theorems.hex_aa.hex_f8.Thm_ConstOverheadCompile_Main_Supplement_amplify_heralded_weighted
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

theorem solution :
    ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∃ (B' : ℕ) (U : Circuit CliffordT (kWidth (taylorK c n) + B'))
        (g : Fin (taylorK c n + 1) → EuclideanSpace ℂ (Qubits B')),
        (((kWidth (taylorK c n) + B' : ℕ) : ℝ) ≤ C * n) ∧
        (U.size : ℝ) ≤ C * n ∧
        (∀ k, ‖g k‖ = 1) ∧
        ‖act U.unitary (zeroKet (kWidth (taylorK c n) + B')) -
            ∑ k : Fin (taylorK c n + 1),
              ((Real.sqrt (alphaK (taylorK c n) k) : ℝ) : ℂ) •
                kTensor (kWidth (taylorK c n)) k (g k)‖ ≤ ((1 : ℝ) / 2) ^ (4 * n) := by
  obtain ⟨δ, C₁, hδ, hC₁, hh⟩ := prepare_taylor_heralded
  obtain ⟨d, C₂, hC₂, ha⟩ := amplify_heralded_weighted δ hδ
  refine ⟨1, ?_⟩
  intro c hc
  obtain ⟨D, hD, hsize⟩ := taylor_register_cost c (by linarith)
  refine ⟨C₂*(2*C₁*(D+4+d)+4+d+1), ?_⟩
  intro n hn
  let K := taylorK c n
  let r := kWidth K
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨hK,hKr⟩ := hsize n hn
  have hKr' : (K:ℝ)*(r:ℝ)≤D*n := hKr
  obtain ⟨b,a,U,g,p,hp,hp1,hwidth,hgate,hg,hunit,herr⟩ := hh K (4*n+d) hK (by omega)
  obtain ⟨B',V,g',hw,hv,hg',he⟩ := ha r K b a (4*n) p
    (fun k => (Real.sqrt (alphaK K k):ℂ)) g U (by omega) hp hp1 hg hunit herr
  have hprecision : (4*n+d:ℕ) ≤ (4*n+d+1)*1 := by omega
  have hprecision' : (d:ℝ) ≤ (d:ℝ)*n := by simpa using mul_le_mul_of_nonneg_left hn' (show (0:ℝ)≤d by positivity)
  have hb₁ : ((r+b+a:ℕ):ℝ) ≤ C₁*((D+4+d)*n) := by
    apply hwidth.trans
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    push_cast
    change (K:ℝ)*(r:ℝ)+ (4*(n:ℝ)+d) ≤ _
    nlinarith
  have hb₂ : (U.size:ℝ) ≤ C₁*((D+4+d)*n) := by
    apply hgate.trans
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    push_cast
    change (K:ℝ)*(r:ℝ)+ (4*(n:ℝ)+d) ≤ _
    nlinarith
  have hsum : ((r+b+a:ℕ):ℝ)+(U.size:ℝ)+(4*n:ℕ)+d+1 ≤
       (2*C₁*(D+4+d)+4+d+1)*n := by
    push_cast
    push_cast at hb₁
    nlinarith only [hb₁,hb₂,hprecision',hn']
  have hfin : C₂*(((r+b+a:ℕ):ℝ)+(U.size:ℝ)+(4*n:ℕ)+d+1) ≤
      C₂*(2*C₁*(D+4+d)+4+d+1)*n := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum hC₂.le
  exact ⟨B',V,g',hw.trans hfin,hv.trans hfin,hg',he⟩
