-- Prove2me | solution 1 for Formalism.L2.Col.GSD.ipEmb_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:39:32.511322+00:00
-- url     : https://prove2.me/submissions/209a9ea6-b87b-43b9-bfdf-283d8bef03b9

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_bf.hex_00.Thm_Formalism_L2_Col_GSD_pairEmb_pos
import Theorems.hex_67.hex_70.Thm_Formalism_L2_Col_GSD_pairEmb_nonneg
import Theorems.hex_3c.hex_4e.Thm_Formalism_L2_Col_GSD_exists_rep_ne
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq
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
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
namespace Formalism.L2.Col
namespace GSD
theorem _root_.solution (h : S.Ok) (σ : K →+* ℂ) (hG : (S.gramV.map σ).PosDef) {φ : S.EqFun} (hφ : φ ≠ 0) :
    0 < S.ipEmb h σ φ φ := by
  let _ : Fintype S.Cl := h.fintypeCl
  obtain ⟨c0, hc0⟩ := S.exists_rep_ne S.outSec hφ
  have hw : ∀ c : S.Cl, (0 : ℂ) < (((S.toCSD h).wt c : ℕ) : ℂ)⁻¹ := by
    intro c
    have h1 : 0 < (S.toCSD h).wt c := by
      rw [S.wt_eq]
      have := h.fin_stab (S.outSec.rep c)
      exact Nat.card_pos
    have h2 : (0 : ℂ) < (((S.toCSD h).wt c : ℕ) : ℂ) := by exact_mod_cast h1
    exact inv_pos.mpr h2
  unfold GSD.ipEmb
  exact Finset.sum_pos' (fun c _ => mul_nonneg (hw c).le (S.pairEmb_nonneg σ hG _))
    ⟨c0, Finset.mem_univ _, mul_pos (hw c0) (S.pairEmb_pos σ hG hc0)⟩
end GSD
end Formalism.L2.Col
