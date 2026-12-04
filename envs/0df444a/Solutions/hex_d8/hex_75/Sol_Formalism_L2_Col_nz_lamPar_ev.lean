-- Prove2me | solution 1 for Formalism.L2.Col.nz_lamPar_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:31:24.771503+00:00
-- url     : https://prove2.me/submissions/009af048-9cbe-4e66-834b-b15b6532f04f

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_f0.hex_44.Thm_Formalism_L2_Col_nz_blkDet
import Theorems.hex_be.hex_f0.Thm_Formalism_L2_Col_blockZero_permutation_eq_one
import Theorems.hex_32.hex_25.Thm_Formalism_L2_Col_detChar_apply
import Theorems.hex_b6.hex_aa.Thm_Formalism_L2_Col_lamPar_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
variable {κ K : Type} [CommRing κ] [Field K]
namespace Formalism.L2.Col
theorem _root_.solution {r : ℕ} (h : r ≤ n) (bl : List ℕ) (H₀ : Subgroup (GL (Fin r) κ)) (lam₀ : ↥H₀ →* Kˣ) (χ : ℕ → κˣ →* Kˣ)
    (s : Equiv.Perm (Fin n)) (hfix : ∀ b : Fin n, b.val < r → s b = b)
    (hco : ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) (hχ : ∀ (c : ℕ) (ε : ℤˣ), χ c (sgnU κ ε) = 1) :
    (⟨HPar n κ h bl H₀, lamPar h bl lam₀ χ⟩ : Lev κ K n).ev (permGL κ s) = 1 := by
  by_cases hm : permGL κ s ∈ HPar n κ h bl H₀
  · rw [Lev.ev_of_mem _ hm]
    show lamPar h bl lam₀ χ ⟨permGL κ s, hm⟩ = 1
    rw [lamPar_apply, detChar_apply]
    have h1 : (⟨blk0 n κ h bl ⟨permGL κ s, HPar_le h bl H₀ hm⟩, (mem_HPar.mp hm).2⟩ : ↥H₀) = 1 :=
      Subtype.ext (blockZero_permutation_eq_one h bl s hfix _)
    rw [h1, map_one, one_mul]
    refine Finset.prod_eq_one fun c _ => ?_
    obtain ⟨ε, hε⟩ := nz_blkDet (β := coarse r bl) s hco (c + 1)
    rw [hε κ, hχ]
  · exact dif_neg hm
end Formalism.L2.Col
