-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOfTest.splitComps_of_isTowerOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:55:14.603718+00:00
-- url     : https://prove2.me/submissions/96deb31e-e5a1-4763-91f4-f54daa7b2dd7

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitCompsOfIsTowerOf
import Theorems.hex_ca.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_factor
import Theorems.hex_7d.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_spec_inj
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_nogen
import Theorems.hex_9e.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_spec_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOfTest
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.TowerOfTest
theorem _root_.solution {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
    {T : Top.RootTower (CMType H) (D.p + D.q)} (h : IsTowerOf Y T) : SplitComps Y := by
  obtain ⟨o, -⟩ := h
  haveI := c.fin
  haveI : NumberField c.F := {}
  intro Ω _ ξ cst hξ hs a ha
  obtain ⟨k, hk⟩ := o.comp_onto (genPt ξ) (CptInh.nogen ξ hξ)
  obtain ⟨i, hi⟩ := factor ξ hξ (o.Fx k).ξf hk
  let R := o.Or 0 k
  have e0 : ((R.g.comp i).comp cst).comp (algebraMap (𝓞 c.F) c.F) = R.𝔐.cst.comp (algebraMap (𝓞 c.F) c.F) := by
    apply spec_inj
    have h1 := R.𝔐.cst_over
    rw [← Category.assoc, R.g_over, hi, Category.assoc, Category.assoc, hs] at h1
    refine Eq.trans ?_ h1
    change _ = Spec.map (CommRingCat.ofHom R.g) ≫ Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom _)
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have e : (R.g.comp i).comp cst = R.𝔐.cst := IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 c.F)) e0
  obtain ⟨b, hb⟩ := R.g_const (i a) (ha.algHom i.toIntAlgHom)
  refine ⟨b, (R.g.comp i).injective ?_⟩
  rw [← e] at hb
  exact hb
end GlobalTheory.CompanionTheory.Ar.TowerOfTest
