-- Prove2me | solution 1 for GlobalTheory.SecTransport.exists_secOn_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:53:42.823567+00:00
-- url     : https://prove2.me/submissions/4e088096-960a-4116-9d3a-87b75ac1138f

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_94.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFibrewiseThetaOfOpenImmersionCover
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsPushforwardOpenImmersion
import Theorems.hex_7e.hex_5b.Thm_GlobalTheory_ThetaLocal_exists_secOn_push
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SecTransport
namespace GlobalTheory.SecTransport
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}} (t : SAB H S) (t' : SAB H S') (v : S' ⟶ S) [IsOpenImmersion v] (n : SABMap t' t v) (U' : S'.Opens) (θ' : ∀ i, Γ(t'.G.left, t'.G.hom ⁻¹ᵁ U' ⊓ t'.PP.L.U i)), θ' ∈ secOn t'.PP.L (t'.G.hom ⁻¹ᵁ U') → ∃ θ : ∀ i, Γ(t.G.left, t.G.hom ⁻¹ᵁ (v ''ᵁ U') ⊓ t.PP.L.U i), θ ∈ secOn t.PP.L (t.G.hom ⁻¹ᵁ (v ''ᵁ U')) ∧ ∀ (g : t'.G.left) (j : t'.PP.L.ι), g ∈ t'.G.left.basicOpen (θ' j) → ∃ i, n.φ.base g ∈ t.G.left.basicOpen (θ i) := by
  intro E _ _ _ H S S' t t' v _ n U' θ' hθ'
  have h := n.cart.1
  have : IsOpenImmersion n.cm.F := MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip ‹_›
  obtain ⟨w, g, -⟩ := n.lin
  have sq : ∀ x, t.G.hom (n.cm.F x) = v (t'.G.hom x) := fun x => by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  have hr : t.G.hom ⁻¹ᵁ (v ''ᵁ U') ≤ n.cm.F.opensRange := by
    rintro x ⟨y', -, e⟩
    obtain ⟨x', h₁, -⟩ := Scheme.exists_preimage_of_isPullback h x y' e.symm
    exact ⟨x', h₁⟩
  have hW : n.cm.F ⁻¹ᵁ (t.G.hom ⁻¹ᵁ (v ''ᵁ U')) ≤ t'.G.hom ⁻¹ᵁ U' := by
    rintro x ⟨y', hy', e⟩
    have e' : y' = t'.G.hom x := v.isOpenEmbedding.injective (e.trans (sq x))
    show t'.G.hom x ∈ U'
    rw [← e']; exact hy'
  obtain ⟨θ, hθ, hb⟩ := GlobalTheory.ThetaLocal.exists_secOn_push t.PP.isLB t'.PP.isLB ⟨w, g⟩ hr hW hθ'
  refine ⟨θ, hθ, fun x k hk => ?_⟩
  obtain ⟨j, hj⟩ := ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_chart t.PP.isLB (n.cm.F x)
  have hx : t'.G.hom x ∈ U' := (t'.G.left.basicOpen_le _ hk).1
  exact ⟨j, hb x ⟨t'.G.hom x, hx, (sq x).symm⟩ j k hj hk⟩
end GlobalTheory.SecTransport
