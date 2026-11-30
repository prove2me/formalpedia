-- Prove2me | solution 1 for Auto.aux_whitneyM3_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:19:22.089601+00:00
-- url     : https://prove2.me/submissions/c88311ff-d72e-42c2-b911-d762a8b2fac3

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_be.hex_82.Thm_Auto_aux_planeRescale_decay
public import Theorems.hex_c0.hex_dd.Thm_Auto_aux_whitney_windowRescale_decay_of_bracket
public import Theorems.hex_53.hex_67.Thm_Auto_aux_whitney_f_decay
public import Theorems.hex_65.hex_a6.Thm_Auto_aux_whitney_tensorSquare_decay
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_70.hex_4e.Thm_Auto_constantPhiJProposition


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 psi : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData)
    (hpsiDecay : ∀ x : ℝ,
      |psi x| ≤ (2 : ℝ) ^ 9 * C_phiJProperties * bracketBump x ^ 2)
    (j : ℤ) (v : RealPlane) :
    |aux_planeRescale (a j) Psi.kernel v -
        (2 * tensorSquare (fun x =>
            aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
              aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
          tensorSquare (aux_windowRescale psi (a j)) v)| ≤
      (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) *
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).2) := by
  have ht : 0 < a j := (ha j).1
  let B0 : ℝ := scaledBracketBumpReal (3 / 2 : ℝ) (a j) v.1 *
    scaledBracketBumpReal (3 / 2 : ℝ) (a j) v.2
  let B1 : ℝ := scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W 1 v).1) *
    scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W 1 v).2)
  let S : ℝ := B0 + B1
  have hB0 : 0 ≤ B0 := by
    dsimp [B0]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
  have hB1 : 0 ≤ B1 := by
    dsimp [B1]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
  have hS : 0 ≤ S := add_nonneg hB0 hB1
  have hK : |aux_planeRescale (a j) Psi.kernel v| ≤ S := by
    have h := aux_planeRescale_decay Psi ht v
    simpa [S, B0, B1, W, Fin.sum_univ_two] using h
  have hCp : 0 ≤ C_phiJProperties := by
    rw [constantPhiJProposition]
    positivity
  have hpwindow : ∀ x : ℝ, |aux_windowRescale psi (a j) x| ≤
      ((2 : ℝ) ^ 9 * C_phiJProperties) * scaledBracketBump 2 (a j) x := by
    intro x
    exact aux_whitney_windowRescale_decay_of_bracket psi
      ((2 : ℝ) ^ 9 * C_phiJProperties) hpsiDecay ht x
  have hpTraw := aux_whitney_tensorSquare_decay (aux_windowRescale psi (a j))
    ((2 : ℝ) ^ 9 * C_phiJProperties)
    (mul_nonneg (by positivity) hCp) ht hpwindow v
  have hpT : |tensorSquare (aux_windowRescale psi (a j)) v| ≤
      (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 * B0 := by
    convert hpTraw using 1; norm_num; ring
  have hCu : 0 ≤ C_uniPair := by norm_num [C_uniPair]
  have hfwindow : ∀ x : ℝ,
      |aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
        aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x| ≤
        ((2 : ℝ) ^ 9 * C_uniPair) * scaledBracketBump 2 (a j) x := by
    intro x
    exact aux_whitney_f_decay phi0 phi1 hpair ht x
  have hfTraw := aux_whitney_tensorSquare_decay
    (fun x => aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
      aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x)
    ((2 : ℝ) ^ 9 * C_uniPair)
    (mul_nonneg (by positivity) hCu) ht hfwindow v
  have hfT : |tensorSquare (fun x =>
      aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
        aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v| ≤
      (2 : ℝ) ^ 18 * C_uniPair ^ 2 * B0 := by
    convert hfTraw using 1; norm_num; ring
  have hsub : |2 * tensorSquare (fun x =>
      aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
        aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
      tensorSquare (aux_windowRescale psi (a j)) v| ≤
      2 * |tensorSquare (fun x =>
        aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
          aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v| +
        |tensorSquare (aux_windowRescale psi (a j)) v| := by
    calc
      |2 * tensorSquare (fun x =>
          aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
            aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
          tensorSquare (aux_windowRescale psi (a j)) v| ≤
        |2 * tensorSquare (fun x =>
          aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
            aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v| +
          |tensorSquare (aux_windowRescale psi (a j)) v| := by
            simpa using (abs_sub_le
              (2 * tensorSquare (fun x =>
                aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
                  aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v) 0
              (tensorSquare (aux_windowRescale psi (a j)) v))
      _ = _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hcoeff : 1 + (2 : ℝ) ^ 19 * C_uniPair ^ 2 +
      (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 ≤
        (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) := by
    rw [constantPhiJProposition]
    norm_num [C_uniPair]
  have hmain : |aux_planeRescale (a j) Psi.kernel v -
      (2 * tensorSquare (fun x =>
          aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
            aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
        tensorSquare (aux_windowRescale psi (a j)) v)| ≤
      S + (2 : ℝ) ^ 19 * C_uniPair ^ 2 * B0 +
        (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 * B0 := by
    calc
      |aux_planeRescale (a j) Psi.kernel v -
          (2 * tensorSquare (fun x =>
              aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
                aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
            tensorSquare (aux_windowRescale psi (a j)) v)| ≤
        |aux_planeRescale (a j) Psi.kernel v| +
          |2 * tensorSquare (fun x =>
              aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
                aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
            tensorSquare (aux_windowRescale psi (a j)) v| := by
              calc
                _ ≤ |aux_planeRescale (a j) Psi.kernel v| +
                    |0 - (2 * tensorSquare (fun x =>
                      aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
                        aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
                      tensorSquare (aux_windowRescale psi (a j)) v)| :=
                  by simpa using
                    (abs_sub_le (aux_planeRescale (a j) Psi.kernel v) 0
                      (2 * tensorSquare (fun x =>
                        aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
                          aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
                        tensorSquare (aux_windowRescale psi (a j)) v))
                _ = _ := by rw [zero_sub, abs_neg]
      _ ≤ |aux_planeRescale (a j) Psi.kernel v| +
          (2 * |tensorSquare (fun x =>
            aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
              aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v| +
            |tensorSquare (aux_windowRescale psi (a j)) v|) :=
        by simpa [add_comm] using
          (add_le_add_left hsub |aux_planeRescale (a j) Psi.kernel v|)
      _ ≤ S +
          (2 * ((2 : ℝ) ^ 18 * C_uniPair ^ 2 * B0) +
            (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 * B0) :=
        add_le_add hK (add_le_add (mul_le_mul_of_nonneg_left hfT (by norm_num)) hpT)
      _ = S + (2 : ℝ) ^ 19 * C_uniPair ^ 2 * B0 +
          (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 * B0 := by ring
  have hB0le : B0 ≤ S := by
    dsimp [S]
    linarith
  have hqf : 0 ≤ (2 : ℝ) ^ 19 * C_uniPair ^ 2 := by positivity
  have hqp : 0 ≤ (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 := by positivity
  have hterms : S + (2 : ℝ) ^ 19 * C_uniPair ^ 2 * B0 +
      (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 * B0 ≤
        (1 + (2 : ℝ) ^ 19 * C_uniPair ^ 2 +
          (2 : ℝ) ^ 18 * C_phiJProperties ^ 2) * S := by
    calc
      S + (2 : ℝ) ^ 19 * C_uniPair ^ 2 * B0 +
          (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 * B0 ≤
        S + (2 : ℝ) ^ 19 * C_uniPair ^ 2 * S +
          (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 * S := by
            gcongr
      _ = _ := by ring
  calc
    |aux_planeRescale (a j) Psi.kernel v -
        (2 * tensorSquare (fun x =>
            aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
              aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
          tensorSquare (aux_windowRescale psi (a j)) v)| ≤
      S + (2 : ℝ) ^ 19 * C_uniPair ^ 2 * B0 +
        (2 : ℝ) ^ 18 * C_phiJProperties ^ 2 * B0 := hmain
    _ ≤ (1 + (2 : ℝ) ^ 19 * C_uniPair ^ 2 +
        (2 : ℝ) ^ 18 * C_phiJProperties ^ 2) * S := hterms
    _ ≤ (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) * S :=
      mul_le_mul_of_nonneg_right hcoeff hS
    _ = (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) *
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).2) := by
      congr 1
      simp [S, B0, B1, W, Fin.sum_univ_two]
end Auto
