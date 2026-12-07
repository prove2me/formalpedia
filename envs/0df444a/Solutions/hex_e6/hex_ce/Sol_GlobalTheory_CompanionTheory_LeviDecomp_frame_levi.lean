-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviDecomp.frame_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:48:38.959009+00:00
-- url     : https://prove2.me/submissions/a7c3c909-53e7-466c-8061-52df84b036cd

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecomposition
import Theorems.hex_0d.hex_a1.Thm_GlobalTheory_CompanionTheory_LeviDecomp_piM_sandwich
import Theorems.hex_5e.hex_58.Thm_GlobalTheory_CompanionTheory_LeviDecomp_leviM_mul
import Theorems.hex_d8.hex_e3.Thm_GlobalTheory_CompanionTheory_LeviDecomp_cT_leviM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviDecomp
variable {n r : ℕ} {R : Type} [CommRing R] {s : R →+* R} {Jm : Matrix (Fin n) (Fin n) R}
  {X Y : Matrix (Fin n) (Fin r) R}
namespace GlobalTheory.CompanionTheory.LeviDecomp
theorem _root_.solution (hF : PFr s Jm X Y) {g h : Matrix (Fin n) (Fin n) R} {B Q D Di : Matrix (Fin r) (Fin r) R}
    (hgh : g * h = 1) (hhg : h * g = 1) (hg : cT s g * Jm * g = Jm) (hh : cT s h * Jm * h = Jm)
    (hgX : g * X = X * B) (hhX : h * X = X * Q) (hD : D * Di = 1) (hDi : Di * D = 1) :
    leviM X Y (cT s X * Jm) (cT s Y * Jm) D (cT s Di) g * leviM X Y (cT s X * Jm) (cT s Y * Jm) Di (cT s D) h = 1 ∧
    leviM X Y (cT s X * Jm) (cT s Y * Jm) Di (cT s D) h * leviM X Y (cT s X * Jm) (cT s Y * Jm) D (cT s Di) g = 1 ∧
    cT s (leviM X Y (cT s X * Jm) (cT s Y * Jm) D (cT s Di) g) * Jm *
      leviM X Y (cT s X * Jm) (cT s Y * Jm) D (cT s Di) g = Jm ∧
    cT s X * Jm * h = cT s B * (cT s X * Jm) := by
  have hgJ : cT s g * Jm = Jm * h := by
    conv_rhs => rw [← hg]
    rw [Matrix.mul_assoc _ g h, hgh, Matrix.mul_one]
  have hhJ : cT s h * Jm = Jm * g := by
    conv_rhs => rw [← hh]
    rw [Matrix.mul_assoc _ h g, hhg, Matrix.mul_one]
  have hC : cT s X * Jm * h = cT s B * (cT s X * Jm) := by
    rw [Matrix.mul_assoc, ← hgJ, ← Matrix.mul_assoc, ← Formalism.UG.cT_mul, hgX, Formalism.UG.cT_mul, Matrix.mul_assoc]
  have hC' : cT s X * Jm * g = cT s Q * (cT s X * Jm) := by
    rw [Matrix.mul_assoc, ← hhJ, ← Matrix.mul_assoc, ← Formalism.UG.cT_mul, hhX, Formalism.UG.cT_mul, Matrix.mul_assoc]
  have hxx : cT s X * Jm * X = 0 := hF.xx
  have hxy : cT s X * Jm * Y = 1 := hF.xy
  have hyx : cT s Y * Jm * X = 1 := hF.yx
  have hyy : cT s Y * Jm * Y = 0 := hF.yy
  have c1 : cT s Di * cT s D = 1 := by rw [← Formalism.UG.cT_mul, hD, Formalism.UG.cT_one]
  have c2 : cT s D * cT s Di = 1 := by rw [← Formalism.UG.cT_mul, hDi, Formalism.UG.cT_one]
  have m1 := leviM_mul hxx hxy hyx hyy hD c1 (piM_sandwich hxx hxy hyx hyy hgh hgX hC)
  have m2 := leviM_mul hxx hxy hyx hyy hDi c2 (piM_sandwich hxx hxy hyx hyy hhg hhX hC')
  refine ⟨m1, m2, ?_, hC⟩
  rw [cT_leviM_mul hF D (cT s Di) hgJ, hF.cc, Matrix.mul_assoc, m2, Matrix.mul_one]
end GlobalTheory.CompanionTheory.LeviDecomp
