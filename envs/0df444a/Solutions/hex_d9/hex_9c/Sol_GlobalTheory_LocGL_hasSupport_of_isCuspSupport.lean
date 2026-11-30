-- Prove2me | solution 1 for GlobalTheory.LocGL.hasSupport_of_isCuspSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:40.033855+00:00
-- url     : https://prove2.me/submissions/e90be36d-0faf-40c2-818a-2108114cdbaf

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {n : Type} [Fintype n] [DecidableEq n] {π : Representation ℂ (GL n k) V} {s : Multiset (IrrGL k)}
namespace GlobalTheory.LocGL
theorem _root_.solution {h : ℕ} {d : Fin h → ℕ} {X : Fin h → Type} [∀ a, AddCommGroup (X a)]
    [∀ a, Module ℂ (X a)] {σ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)} (H : IsCuspSupport π d σ) :
    HasSupport π (Finset.univ.val.map fun a => IrrGL.of (σ a) (H.2.1 a).2.2.1 (H.2.1 a).2.1) := by
  obtain ⟨e, hs⟩ := H.2.2
  let x : Fin h → IrrGL k := fun a => IrrGL.of (σ a) (H.2.1 a).2.2.1 (H.2.1 a).2.1
  have φ : ∀ a, (σ a).Equiv (x a).rep := fun a => IrrGL.equivOf (σ a) (H.2.1 a).2.2.1 (H.2.1 a).2.1
  refine ⟨h, x, rfl, H.1, fun a => ⟨(H.2.1 a).1, isIrreducible_of_equiv (φ a) (H.2.1 a).2.1,
    isCuspidal_of_equiv (φ a) (H.2.1 a).2.2⟩, e, hs.trans ?_⟩
  exact IsSubquotient.of_surjective (multiProdEquiv e φ).symm.toIntertwiningMap (EquivLike.surjective (multiProdEquiv e φ).symm)
end GlobalTheory.LocGL
