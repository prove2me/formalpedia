-- Prove2me | solution 1 for GlobalTheory.DenseGlue.unit_eq_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:12:49.173232+00:00
-- url     : https://prove2.me/submissions/25a1ff7b-09ee-4a5c-ac10-11a01d25537e

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_a0.hex_11.Thm_GlobalTheory_PicGlue_germ_pull_eq_stalkMap
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue
namespace GlobalTheory.DenseGlue
theorem _root_.solution {X P : Scheme.{0}} [IsLocallyNoetherian X] [IsReduced X] (U : X.Opens)
    [IsDominant U.ι] (p : P ⟶ X) [Flat p] {O : P.Opens} {s t : Γ(P, O)ˣ}
    (h : ∀ x ∈ O, x ∈ p ⁻¹ᵁ U → gm (𝟙 P) x O s = gm (𝟙 P) x O t) : s = t := by
  have := IsSchemeTheoreticallyDominant.of_isDominant U.ι
  have hJ := (pullback.fst p U.ι).app_injective
  refine Units.map_injective (f := ((pullback.fst p U.ι).app O).hom.toMonoidHom) (hJ _) ?_
  change pullU _ _ _ = pullU _ _ _
  refine unit_ext fun q hq ↦ ?_
  have hq' : pullback.fst p U.ι q ∈ Set.range (pullback.fst p U.ι) := ⟨q, rfl⟩
  rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι] at hq'
  rw [gm_pull _ _ q _ hq, gm_pull _ _ q _ hq, Category.id_comp, germ_pull_eq_stalkMap _ q O hq,
    germ_pull_eq_stalkMap _ q O hq, h _ hq hq']
end GlobalTheory.DenseGlue
