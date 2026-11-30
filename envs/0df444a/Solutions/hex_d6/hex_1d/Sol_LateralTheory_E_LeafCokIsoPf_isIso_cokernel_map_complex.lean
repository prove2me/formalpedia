-- Prove2me | solution 1 for LateralTheory.E.LeafCokIsoPf.isIso_cokernel_map_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:56.831128+00:00
-- url     : https://prove2.me/submissions/592807a3-81cd-4020-8e54-f16fbf29ef7d

import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
import Definitions.hex_7e.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_LeafCokIsoPf
import Theorems.hex_38.hex_f7.Thm_LateralTheory_E_LeafCokIsoPf_isIso_cokernel_map_of_isPushout

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.LeafCokIsoPf
namespace LateralTheory.E.LeafCokIsoPf
theorem _root_.solution {C : Type*} [Category C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
    {K' L' K L : HomologicalComplex C c}
    (a : K' ⟶ L') (u : K' ⟶ K) (v : L' ⟶ L) (b : K ⟶ L) (w : a ≫ v = u ≫ b)
    (hpo : ∀ n, IsPushout (a.f n) (u.f n) (v.f n) (b.f n)) :
    IsIso (cokernel.map a b u v w) := by
  suffices hc : ∀ n, IsIso ((cokernel.map a b u v w).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  intro n
  let G : HomologicalComplex C c ⥤ C := HomologicalComplex.eval C c n
  have w' : G.map a ≫ G.map v = G.map u ≫ G.map b := by
    rw [← G.map_comp, w, G.map_comp]
  have h1 : IsIso (cokernel.map (G.map a) (G.map b) (G.map u) (G.map v) w') :=
    isIso_cokernel_map_of_isPushout (G.map a) (G.map u) (G.map v) (G.map b) w' (hpo n)
  have e : cokernelComparison a G ≫ G.map (cokernel.map a b u v w) =
      cokernel.map (G.map a) (G.map b) (G.map u) (G.map v) w' ≫ cokernelComparison b G := by
    rw [← cancel_epi (cokernel.π (G.map a))]
    rw [π_comp_cokernelComparison_assoc, ← G.map_comp, cokernel.π_desc, G.map_comp,
      cokernel.π_desc_assoc, Category.assoc, π_comp_cokernelComparison]
  have : IsIso (cokernelComparison a G ≫ G.map (cokernel.map a b u v w)) := by rw [e]; infer_instance
  exact IsIso.of_isIso_comp_left (cokernelComparison a G) (G.map (cokernel.map a b u v w))
end LateralTheory.E.LeafCokIsoPf
