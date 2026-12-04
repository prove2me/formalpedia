-- Prove2me | solution 1 for GlobalTheory.Mem.Df.cols_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:10:47.046835+00:00
-- url     : https://prove2.me/submissions/ff7f1ff5-faf7-472b-a8c0-d662431ec88c

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_c3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerProductPositiveDefinite
import Definitions.hex_74.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumPosHerm
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroColumnsClassSumFormPosDef
import Theorems.hex_c3.hex_82.Thm_GlobalTheory_Mem_Df_cols_ipC_herm
import Theorems.hex_ed.hex_4c.Thm_GlobalTheory_Mem_ipC_zero_re_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df
namespace GlobalTheory.Mem.Df
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (hX : B.fields.Ok),
    SpectralModel.ColsPos (I.cols l) := by
  intro B X I _ _ l _ u
  refine ⟨fun x _ y _ => cols_ipC_herm I l u x y, fun x hx h0 => ?_⟩
  exact ipC_zero_re_pos B (I.cols l) u (fun φ ψ => (cols_ipC_herm I l u ψ.1 φ.1).symm) ⟨x, hx⟩
    (fun h => h0 (congrArg Subtype.val h))
end GlobalTheory.Mem.Df
