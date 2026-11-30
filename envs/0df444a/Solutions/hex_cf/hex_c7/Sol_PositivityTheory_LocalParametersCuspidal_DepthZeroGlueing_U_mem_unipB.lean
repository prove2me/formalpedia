-- Prove2me | solution 1 for PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.U_mem_unipB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:28.565569+00:00
-- url     : https://prove2.me/submissions/211d6983-f954-4bed-abf3-5721d59c6934

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Theorems.hex_80.hex_72.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_U_val
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
theorem _root_.solution (hP : ∀ a b c, P a b → P b c → False) (hlt : ∀ a b, P a b → a < b)
    (X : Matrix (Fin N) (Fin N) k) : U P hP X ∈ unipB k (Fin N) := by
  rw [mem_unipB]
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [U_val, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), maskM,
      if_neg (fun h => absurd (hlt i j h) (not_lt.2 hji.le)), add_zero]
  · rw [U_val, Matrix.add_apply, Matrix.one_apply_eq, maskM, if_neg (fun h => lt_irrefl _ (hlt i i h)), add_zero]
end PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
