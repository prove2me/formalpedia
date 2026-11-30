-- Prove2me | solution 1 for LateralTheory.E.LeafTwResHtpyPf.tw_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:06.822878+00:00
-- url     : https://prove2.me/submissions/f1dfdf2b-fcec-4201-8ec3-44a401bf7c29

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_7c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwResHtpyPf
import Theorems.hex_c2.hex_78.Thm_LateralTheory_E_LeafTwResHtpyPf_sh_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwResHtpyPf
namespace LateralTheory.E.LeafTwResHtpyPf
theorem _root_.solution (q : ℕ) (i : ℤ) {X : Shv (ZMod q)} (φ ψ : tw q i ⟶ X)
    (h : ∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)), Sec.map φ (twGen i ζ) = Sec.map ψ (twGen i ζ)) : φ = ψ := by
  apply sh_ext
  ext U : 2
  apply ModuleCat.hom_ext
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun ζ => LinearMap.ext_ring ?_)
  exact h U.unop ζ
end LateralTheory.E.LeafTwResHtpyPf
