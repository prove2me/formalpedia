-- Prove2me | solution 2 for GlobalTheory.IdTorus.torusFrame_mul_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:48:13.576624+00:00
-- url     : https://prove2.me/submissions/e160818b-4f0d-416d-bcf5-15869a8b01cd

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_a3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerLast
import Definitions.hex_ba.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPoints
import Theorems.hex_27.hex_0c.Thm_GlobalTheory_IdTorus_torusFrame_mul
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_da.hex_15.Thm_GlobalTheory_StdPar_yx
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
open Formalism.UG (cT)
namespace GlobalTheory.IdTorus
section Rat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem diagonal_sub_one_comb {R : Type} [CommRing R] {r : ℕ} (a b : Fin r → R) :
    diagonal (fun k => a k - 1) + diagonal (fun k => b k - 1) + diagonal (fun k => a k - 1) * diagonal (fun k => b k - 1) =
      diagonal (fun k => a k * b k - 1) := by
  rw [diagonal_mul_diagonal, diagonal_add, diagonal_add]; congr 1; funext k; ring
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
example (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) : cT (σ : E →+* E) Y * J * X = 1 :=
  yx hσ hJ hW
end Rat
end GlobalTheory.IdTorus
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.IdTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IdTorus
theorem _root_.solution {R : Type} [CommRing R] {n r : ℕ} {X Y : Matrix (Fin n) (Fin r) R}
    {Xs Ys : Matrix (Fin r) (Fin n) R} (hxx : Xs * X = 0) (hyy : Ys * Y = 0) (hxy : Xs * Y = 1) (hyx : Ys * X = 1)
    (d d' c c' : Fin r → R) :
    (1 + X * diagonal (fun k => d k - 1) * Ys + Y * diagonal (fun k => d' k - 1) * Xs) *
      (1 + X * diagonal (fun k => c k - 1) * Ys + Y * diagonal (fun k => c' k - 1) * Xs) =
      1 + X * diagonal (fun k => d k * c k - 1) * Ys + Y * diagonal (fun k => d' k * c' k - 1) * Xs := by
  rw [torusFrame_mul hxx hyy hxy hyx, diagonal_sub_one_comb, diagonal_sub_one_comb]
end GlobalTheory.IdTorus
