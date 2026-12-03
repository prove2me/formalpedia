-- Prove2me | solution 1 for Formalism.L2.G.ServJoint.lvlE_lvlPr_V0E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:35:48.280127+00:00
-- url     : https://prove2.me/submissions/90970002-fdfd-47af-9963-ddc3228b67fb

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Theorems.hex_a9.hex_0a.Thm_Formalism_L2_G_ServJoint_level_subspace_image_mem
import Theorems.hex_d9.hex_f0.Thm_Formalism_L2_DIV_CSD_lvlIdem_mulVec_of_mem
import Theorems.hex_4a.hex_5c.Thm_Formalism_L2_DIV_level_idempotent_spec
import Theorems.hex_f5.hex_36.Thm_Formalism_L2_DIV_orthogonal_projection_spec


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
    (S.lvlE r P ψ).mulVec ((S.lvlPr r P ψ * S.V0E r X P ψ).mulVec F) = (S.V0E r X P ψ).mulVec F := by
  have hl := (level_idempotent_spec K v0 h0 G P ψ).1
  have h1 : S.lvlE r P ψ * S.lvlPr r P ψ = S.gaMat r (lvlIdem P ψ) :=
    (orthogonal_projection_spec K v0 h0 S hpos G r hr (lvlIdem P ψ) hl.idem hl.selfAdj).2
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1]
  exact CSD.lvlIdem_mulVec_of_mem S r P ψ _ (level_subspace_image_mem S r X P ψ hX F).2
end Formalism.L2.G.ServJoint
