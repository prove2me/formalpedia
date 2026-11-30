-- Prove2me | solution 1 for GlobalTheory.IntFramesCompare.comb_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:53:07.508007+00:00
-- url     : https://prove2.me/submissions/a26972cd-1d85-48d3-a308-dad587b85515

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_EigenLatticeFrames
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_e0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTanAtOfGenericFibre
import Theorems.hex_60.hex_1e.Thm_GlobalTheory_Reg_ReframeEx_comb_iff
import Theorems.hex_32.hex_07.Thm_GlobalTheory_Reg_ReframeEx_comb_single
import Theorems.hex_1a.hex_8c.Thm_GlobalTheory_Reg_ReframeEx_comb_unique
import Theorems.hex_c7.hex_8e.Thm_GlobalTheory_TangentLinear_isCombAt_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntFramesCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeFrames GlobalTheory.Reg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {S : Type} [Field S] {x : Sp S ⟶ Xo.X} {m : ℕ} {u v : Fin m → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left)}
namespace GlobalTheory.IntFramesCompare
theorem _root_.solution (hu : ∀ i, IsTanAt x (u i)) (hv : ∀ i, IsTanAt x (v i)) (M N : Matrix (Fin m) (Fin m) S)
    (hNM : N * M = 1) (h : ∀ i, IsCombAt x v (M i) (u i)) (i : Fin m) : IsCombAt x u (N i) (v i) := by
  have h1 := (ReframeEx.comb_iff hu (N i) _).2 rfl
  have h2 := GlobalTheory.TangentLinear.isCombAt_mulVec E H Dw l Xo S x v hv u M.transpose (N i) _ h h1
  have e : M.transpose.mulVec (N i) = Pi.single i 1 := by
    funext j
    have := congrFun (congrFun hNM i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
    rw [Finset.sum_congr rfl fun k _ => _root_.mul_comm (M k j) (N i k), this]
    simp only [eq_comm]
  rw [e] at h2
  rw [← ReframeEx.comb_unique hv h2 (ReframeEx.comb_single hv i)]
  exact h1
end GlobalTheory.IntFramesCompare
