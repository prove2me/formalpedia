-- Prove2me | solution 1 for GlobalTheory.SymplSkew.cAF_hOF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:08:16.580081+00:00
-- url     : https://prove2.me/submissions/292c856a-9452-49e5-94ea-fa325c94f2f7

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_9a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSymplecticTraceFormAlternatingSwap
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_SymplSkew_cAF_cAF
import Theorems.hex_72.hex_9e.Thm_GlobalTheory_SymplSkew_cAF_incAF
import Theorems.hex_c4.hex_9a.Thm_GlobalTheory_SymplSkew_herm_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open GlobalTheory GlobalTheory.SymplSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) (hσ : ∀ e, σ (σ e) = e) {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E}
    {JT : Matrix (Fin nT) (Fin nT) E} (hS : IsHermND σ JS) (hT : IsHermND σ JT) (x y : WOF F E nS nT) :
    cAF σ (hOF σ JS JT x y) = hOF σ JS JT y x := by
  unfold hOF
  simp only [map_sum, map_mul, cAF_incAF, cAF_cAF σ hσ, herm_inv hS, hT.1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  ring
