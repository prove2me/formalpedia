-- Prove2me | solution 1 for GlobalTheory.SemiPosBir.PosOn.of_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:23.967113+00:00
-- url     : https://prove2.me/submissions/7ab2db5d-2370-4f8c-b553-aeb0cee00cab

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_27.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingOfFlatOfFormallyUnramified
import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
import Definitions.hex_38.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtLevi
import Theorems.hex_71.hex_a8.Thm_GlobalTheory_SemiPosBir_continuousAt_levi
import Theorems.hex_72.hex_be.Thm_GlobalTheory_SemiPosBir_ae_mem
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open GlobalTheory GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CxPts
open GlobalTheory GlobalTheory.SemiPosBir
variable {k : Type} [CommRing k] {X Z : Scheme.{0}} {p : X ⟶ Sp k} {q : Z ⟶ Sp k} {σ : k →+* ℂ}
  {D : ℕ}
namespace GlobalTheory.SemiPosBir
namespace PosOn
theorem _root_.solution [IsDomain k] [IsIntegral X] (hσ : Function.Injective σ)
    {f : CxPts p σ → ℝ} {S : Set (CxPts p σ)} (hS : IsOpen S) (hf : ∀ y ∈ S, CInfAt f y)
    {U : X.Opens} (hU : (U : Set X).Nonempty) (h : PosOn D f (S ∩ ptsIn p σ U)) :
    PosOn D f S := fun c y hy ξ => by
  have ho := (isOpen_over c.e hS).mem_nhds (mem_over c.e hy.1 hy.2)
  have hd : ContDiffAt ℝ 2 (fun v => f (c.e.symm v)) (c.e y) :=
    ((contDiffOn_chart hf c).contDiffAt ho).of_le (by norm_cast)
  have hc := Complex.continuous_re.continuousAt.comp
    (continuousAt_levi (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hd) ξ)
  have hfr := (mem_closure_iff_frequently.1 ((Measure.dense_of_ae (ae_mem hσ c hU)) (c.e y)))
  refine isClosed_Ici.mem_of_frequently_of_tendsto ((hfr.and_eventually ho).mono ?_) hc
  rintro v ⟨h₁, h₂, h₃⟩
  have := h c _ ⟨c.e.map_target h₂, h₃, h₁ h₂⟩ ξ
  rwa [c.e.right_inv h₂] at this
end PosOn
end GlobalTheory.SemiPosBir
