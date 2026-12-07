-- Prove2me | solution 1 for PositivityTheory.Sph.fix_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:56:28.665727+00:00
-- url     : https://prove2.me/submissions/e45c6eba-9517-4b85-ae07-7606c356e833

import Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
import Definitions.hex_4e.hex_c1.Def_Development_WeilBound_ThetaLifts_DoubleEigenvalues_DblEigenW
import Definitions.hex_61.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnrAtDiv
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_aa.hex_05.Thm_GlobalTheory_InertSph_one_mem_KAt
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_34.hex_13.Thm_PositivityTheory_ThKU_Vac_vacFixW
import Theorems.hex_6f.hex_11.Thm_PositivityTheory_ThKU_Vac_vacFixX
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
namespace PositivityTheory.Sph
theorem _root_.solution {B : Base F E} (hB : B.IsGood σ) {X : Spc F E n} {W : Spc F E d} {r s r' s' : ℕ} (hX : X.IsHerm σ B r s)
    (hW : W.IsSkew σ B r' s') {M : Model σ X W} (hM : M.IsGood B.ψ) {χX χW : Chr F E} {om : Rep σ X W}
    (hw : M.IsWeil B.ψ χX χW om) {v : Pl F} (hX' : ∀ u : HeightOneSpectrum (𝓞 E), u.under (𝓞 F) = v → UnrAt χX u)
    (hW' : ∀ u : HeightOneSpectrum (𝓞 E), u.under (𝓞 F) = v → UnrAt χW u)
    {ω : UA σ X.J × UA σ W.J → Module.End ℂ (Fn F n d v)} {ρ : Matrix (Fin n) (Fin d) (AE F E) → Module.End ℂ (Fn F n d v)}
    (hL : IsLocRep M B.ψ om v ω ρ) :
    (∀ g ∈ KAt σ X v, ω (g, 1) (M.vac v) = M.vac v) ∧ (∀ k ∈ KAt σ W v, ω (1, k) (M.vac v) = M.vac v) := by
  have hSB := (hM.vac v).1
  refine ⟨fun g hg => ?_, fun k hk => ?_⟩
  · have hA := PositivityTheory.ThKU.Vac.vacFixX hB hX hW hM hw hW' (k := g) hg
    exact ((hL.acts g hg.1 1 (GlobalTheory.InertSph.one_mem_KAt σ W v).1 _ hSB _).1 hA).symm
  · have hA := PositivityTheory.ThKU.Vac.vacFixW hB hX hW hM hw hX' (k := k) hk
    exact ((hL.acts 1 (GlobalTheory.InertSph.one_mem_KAt σ X v).1 k hk.1 _ hSB _).1 hA).symm
end PositivityTheory.Sph
