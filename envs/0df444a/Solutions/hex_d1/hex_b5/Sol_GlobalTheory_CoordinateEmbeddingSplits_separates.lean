-- Prove2me | solution 1 for GlobalTheory.CoordinateEmbeddingSplits.separates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:19:37.320028+00:00
-- url     : https://prove2.me/submissions/11f89927-1352-4255-9096-e4404c25d500

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Theorems.hex_54.hex_28.Thm_GlobalTheory_CoordinateEmbeddingSplits_coord_embedding
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CoordinateEmbeddingSplits
theorem _root_.solution (x y : infU E n) (hxy : x ≠ y) : ∃ p ∈ Algebra.adjoin ℂ (coeffs E n), p x ≠ p y := by
  by_contra hcon
  refine hxy (Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))))
  have h1 : pInf E (x.1.1.val i j) = pInf E (y.1.1.val i j) := by
    funext w
    refine (coord_embedding w _).symm.trans (Eq.trans ?_ (coord_embedding w _))
    by_contra hne
    exact hcon ⟨_, Algebra.subset_adjoin ⟨w.embedding, i, j, rfl⟩, hne⟩
  have hx : GeneralLinearGroup.map (pFin E) x.1.1 = 1 := x.2
  have hy : GeneralLinearGroup.map (pFin E) y.1.1 = 1 := y.2
  have h2 := congrArg (fun g : GL (Fin n) (Af E) => g.val i j) (hx.trans hy.symm)
  exact Prod.ext ((infEq E).symm.injective h1) h2
end GlobalTheory.CoordinateEmbeddingSplits
