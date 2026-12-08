-- Prove2me | solution 3 for Formalism.MainNotions.G.SymmetricFormBlocks.smul_ite_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:44:19.661725+00:00
-- url     : https://prove2.me/submissions/ef1643d6-6231-4e10-b810-f9bdafedea82

import Definitions.hex_b6.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ValFactSumLe
import Definitions.hex_df.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ProdProdIte
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open Finset Formalism.GM Formalism.GM.M
open scoped Nat
theorem solution (n : ℕ) (c : Prop) [Decidable c] : n • (if c then 1 else 0 : ℕ) = if c then n else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
