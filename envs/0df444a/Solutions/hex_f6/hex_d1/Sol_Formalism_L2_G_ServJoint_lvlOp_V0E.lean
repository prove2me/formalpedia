-- Prove2me | solution 1 for Formalism.L2.G.ServJoint.lvlOp_V0E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:37:31.515847+00:00
-- url     : https://prove2.me/submissions/c559f830-466a-4963-8cdc-d27a9d131024

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Theorems.hex_a9.hex_0a.Thm_Formalism_L2_G_ServJoint_level_subspace_image_mem
import Theorems.hex_fd.hex_71.Thm_Formalism_L2_G_ServJoint_lvlE_lvlPr_V0E
import Theorems.hex_d2.hex_b9.Thm_Formalism_L2_DIV_group_action_matrix_hom
import Theorems.hex_7c.hex_b6.Thm_Formalism_L2_DIV_idemOf_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) {G : Type} [Group G] [Fintype G]
  (r : Representation K G S.Forms) (X : Finset (G → K)) (P : Subgroup G) (ψ : P →* Kˣ)
namespace Formalism.L2.G.ServJoint
theorem _root_.solution {v0 : InfinitePlace K} (h0 : IsConjAt v0) (hpos : (S.H.map v0.embedding).PosDef) (hr : S.ActGood r)
    (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (F : Fin (S.BaseDimension r X P ψ) → K) :
    (S.lvlOp r P ψ (idemOf X)).mulVec ((S.lvlPr r P ψ * S.V0E r X P ψ).mulVec F) =
      (S.lvlPr r P ψ * S.V0E r X P ψ).mulVec F := by
  obtain ⟨y, hy⟩ := (level_subspace_image_mem S r X P ψ hX F).1
  have hfix : (S.gaMat r (idemOf X)).mulVec ((S.V0E r X P ψ).mulVec F) = (S.V0E r X P ψ).mulVec F := by
    rw [← hy, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← (group_action_matrix_hom K S G r).2, idemOf_mul_self X hX]
  unfold CSD.lvlOp
  rw [← Matrix.mulVec_mulVec, lvlE_lvlPr_V0E S r X P ψ h0 hpos hr hX F, ← Matrix.mulVec_mulVec, hfix,
    ← Matrix.mulVec_mulVec]
end Formalism.L2.G.ServJoint
