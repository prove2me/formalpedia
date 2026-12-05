-- Prove2me | solution 2 for GlobalTheory.T.multiplicative_inner_product_model
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:18:55.568151+00:00
-- url     : https://prove2.me/submissions/85a4061b-ddfc-43b2-bbdb-7b4ed628b78c

import Mathlib
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_bd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModelStatement
import Theorems.hex_8c.hex_a8.Thm_GlobalTheory_SchurPolar_isMultiplicityInner_inner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (HM : HMod (MMap M)) (U : Submodule ℂ (MMap M)), HM.Is U (ipM M μ 𝓕) → ∀ x y : HM.H, IsMultIP M μ 𝓕 (HM.e x) (HM.e y) (inner ℂ x y) := by
  first
  | exact GlobalTheory.SchurPolar.isMultiplicityInner_inner
  | (intros; exact GlobalTheory.SchurPolar.isMultiplicityInner_inner)
  | (apply GlobalTheory.SchurPolar.isMultiplicityInner_inner <;> first | assumption | infer_instance)
