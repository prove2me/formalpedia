-- Prove2me | solution 1 for GroundTheory.Global.finrank_eq_one_of_ideleSymbol_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:26:48.897205+00:00
-- url     : https://prove2.me/submissions/c433c9fd-6b9e-4a4b-a02b-3e34aff7c04f

import Mathlib
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Theorems.hex_79.hex_73.Thm_GroundTheory_Global_range_ideleNorm_eq_top_of_ideleSymbol_eq_one
import Theorems.hex_ff.hex_18.Thm_GroundTheory_Global_FirstInequality_finrank_eq_one_of_sup_eq_top
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup IntermediateField
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
namespace GroundTheory.Global
theorem _root_.solution (h : ∀ x, ideleSymbol K L x = 1) :
    Module.finrank K L = 1 :=
  firstInequality.finrank_eq_one_of_sup_eq_top
    (top_le_iff.1 (range_ideleNorm_eq_top_of_ideleSymbol_eq_one L h ▸ le_sup_left))
end GroundTheory.Global
