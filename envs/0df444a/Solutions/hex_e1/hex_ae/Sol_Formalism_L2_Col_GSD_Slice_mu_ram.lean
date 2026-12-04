-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Slice.mu_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:35:43.877836+00:00
-- url     : https://prove2.me/submissions/85812a0b-2e81-4aec-825d-795cfef7e31a

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_20.hex_51.Thm_Formalism_L2_Col_T2_szVec_mul_transpose
import Theorems.hex_66.hex_c2.Thm_Formalism_L2_Col_T2_det_szGram_pos
import Theorems.hex_6a.hex_ab.Thm_Formalism_L2_Col_T2_kron_szVec_injective
import Theorems.hex_e3.hex_da.Thm_Formalism_L2_Col_GSD_Slice_mu_kron
import Theorems.hex_c5.hex_a0.Thm_Formalism_L2_Col_T2_nonempty_SzIdx
import Theorems.hex_38.hex_63.Thm_Formalism_L2_Col_GSD_Slice_map_kron_sz
import Theorems.hex_7c.hex_c4.Thm_Formalism_L2_Col_GSD_Slice_slice_integral_delta_ne_bot
import Theorems.hex_3f.hex_fd.Thm_Formalism_L2_Col_GSD_Slice_mu_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
  {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] [MulAction (∀ i, G i) S.D] [SMulCommClass (∀ i, G i) S.G S.D]
namespace Formalism.L2.Col.GSD
namespace Slice
theorem _root_.solution [IsTotallyComplex K] (σ : S.Slice (∀ i, G i)) (R : S.Rat) (h : S.Ok)
    (hD : ∀ d, Submodule.IsLattice K (S.Del d))
    (hN : ∀ (b : ∀ i, G i) (d : S.D), S.Del (b • d) = S.Del d) (hS0 : S.intDel ≠ ⊥)
    (h2 : ∀ i, 1 < Fintype.card (G i)) (U : Submodule K S.EqFun)
    (hU : U.map (σ.split : S.EqFun →ₗ[K] ((∀ i, G i) → (S.restr σ.T).EqFun)) =
      RamFun.ramFun K G (S.restr σ.T).EqFun) :
    (S.toH h (S.intDel ⊓ U.restrictScalars (𝓞 K))).mu = (S.toH h S.intDel).mu -
      Real.log (((T2.szGram G).det : ℤ) : ℝ) / (Fintype.card (T2.SzIdx G) : ℝ) := by
  have := T2.nonempty_SzIdx G h2
  have e1 := σ.mu_kron R h hD (σ.slice_integral_delta_ne_bot hN hS0) (T2.szVec G) (T2.kron_szVec_injective G)
    (by rw [T2.szVec_mul_transpose]; exact T2.det_szGram_pos G)
  rw [σ.map_kron_sz h hN U hU, T2.szVec_mul_transpose] at e1
  rw [e1, σ.mu_all R h hD hN hS0]
end Slice
end Formalism.L2.Col.GSD
