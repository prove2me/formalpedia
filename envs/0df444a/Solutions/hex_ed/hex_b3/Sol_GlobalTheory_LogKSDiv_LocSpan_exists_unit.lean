-- Prove2me | solution 1 for GlobalTheory.LogKSDiv.LocSpan.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T21:01:57.656363+00:00
-- url     : https://prove2.me/submissions/053d07a2-1863-4792-9fdf-382b5d2df9f9

import Definitions.hex_d9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapCompStalkAlg
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanLogDerGerms
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_78.hex_88.Thm_GlobalTheory_AffineThickening_Lifts_preimage_basicOpen
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_13.hex_95.Thm_GlobalTheory_AmpleSpread_exists_basicOpen_le
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_60.hex_74.Thm_GlobalTheory_PrimitiveRegular_mem_basicOpen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_60.hex_e7.Thm_P2M_GlobalTheory_OrbitSep_j____40f30bf05569
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.LocSpan
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.LogKSDiv.LocSpan
theorem _root_.solution (TF : TorFlag Xo c) (Z : Comp Xo c) (x : X₀ TF.Y Z) (U : TF.Y.X.affineOpens)
    (hx : (barComp TF.Y Z).ι x ∈ U.1) (hint : x ∈ (j₀ TF.Y Z).opensRange) :
    ∃ a ∈ (Scheme.IdealSheafData.vanishingIdeal (LogKS.interior TF.Y).compl).ideal U,
      IsUnit (stalkHom TF Z x U hx a) := by
  have hin : (barComp TF.Y Z).ι x ∈ LogKS.interior TF.Y := by
    obtain ⟨y, rfl⟩ := hint
    refine ⟨i₀ TF.Y Z y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← j₀_ι, Scheme.Hom.comp_apply]
  obtain ⟨a, hle, hxa⟩ := U.2.exists_basicOpen_le (V := U.1 ⊓ LogKS.interior TF.Y) ⟨_, hx, hin⟩ hx
  refine ⟨a, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
    intro p hp
    by_contra hpa
    have h3 : p ∈ PrimeSpectrum.basicOpen a := hpa
    rw [← U.2.fromSpec_preimage_basicOpen] at h3
    exact hp (hle h3).2
  · have h4 : x ∈ (barComp TF.Y Z).ι ⁻¹ᵁ TF.Y.X.basicOpen a := hxa
    rw [Scheme.preimage_basicOpen] at h4
    exact ((X₀ TF.Y Z).mem_basicOpen _ x hx).1 h4
end GlobalTheory.LogKSDiv.LocSpan
