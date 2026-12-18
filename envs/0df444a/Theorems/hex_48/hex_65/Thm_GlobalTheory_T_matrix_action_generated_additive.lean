-- Prove2me | Theorems.hex_48.hex_65.Thm_GlobalTheory_T_matrix_action_generated_additive
-- name    : GlobalTheory.T.matrix_action_generated_additive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:54:50.566737+00:00
-- url     : https://prove2.me/theorems/48659421-af9b-5249-8e0e-57aeb6f8ab71
-- title:
--   T: matrix action generated additive
-- statement:
--   The T construction uses the matrix action generated additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixActionGeneratedAdditiveStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixActionGeneratedAdditiveStatement.lean#L18-L19

import Mathlib
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditive
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_45.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditiveStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrix_action_generated_additive : ∀ (p h o : ℕ) (A Λ : Type) [CommRing A] [CommRing Λ] (π : A) (γ : ℕ → A) (Lie Om : Type) [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] (D : RChain p A h o π γ Lie Om) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (α : Λ → Lie → Lie) (β : Λ → Om → Om) (G : Set Λ), (∀ a b y, α (a + b) y = α a y + α b y) → (∀ a b y, β (a + b) y = β a y + β b y) → Submodule.span ℤ G = ⊤ → (∀ a ∈ G, D.Map D (RingHom.id A) (M a) (α a) (β a)) → ∀ a, D.Map D (RingHom.id A) (M a) (α a) (β a) := by sorry
