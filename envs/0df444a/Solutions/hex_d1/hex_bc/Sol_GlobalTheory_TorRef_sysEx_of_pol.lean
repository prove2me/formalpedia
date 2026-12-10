-- Prove2me | solution 1 for GlobalTheory.TorRef.sysEx_of_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:20:20.673416+00:00
-- url     : https://prove2.me/submissions/b266b441-3f2f-4c47-afa4-396c51ec850d

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ad.hex_f7.Thm_GlobalTheory_Toroidal_mem_genBd_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution (hD : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Level H) (c : Coeff l),
      IsDedFrac (algebraMap (𝓞 c.F) c.F))
    (hSt : PolStableSt) (hTr : PolTransSt) (hSu : PolSuppSt) (hArc : PolArcSt) (hHo : HorizSt) (hDe : PolDescSt)
    (hEx : PolExSt) : SysExSt := by
  intro E _ _ _ H D h1 Xo
  obtain ⟨s, φ, m, hm, htw, hpos, hhom, h⟩ := hEx E H D h1 Xo
  choose Z BD hdom hpol hsm hsnc htor using h
  have hsupp := fun l c hg => hSu E H D l (Xo l) c _ _ (Z l c hg) (BD l c hg) φ (hD E H l c) hpos (hpol l c hg).1
  have hN4 := fun l c hg => hArc E H D Xo s l c hg (Z l c hg) (BD l c hg) φ m hhom (hdom l c hg) (hpol l c hg)
  let T : ∀ l c hg, TorModel (Z l c hg) := fun l c hg =>
    selfTor (Z l c hg) (hsm l c hg) (hsnc l c hg) (htor l c hg) (BD l c hg) (fun x hx => (hsupp l c hg x).1 hx)
      (fun x hx => (hsupp l c hg _).2 (mem_genBd_iff.1 hx)) m hm
  refine ⟨s, ⟨⟨Z, fun l c hg => ⟨fun hA => ?_, hdom l c hg, hN4 l c hg⟩, T, fun l c hg => ⟨(hpol l c hg).2, ?_, ?_⟩,
    fun l c hg l₂ c₂ hg₂ b hl hb => ?_⟩⟩⟩
  · exact hDe E H D Xo s l hg (fun c => Z l c hg) (fun c => BD l c hg) φ m hA htw
      (fun c => ⟨hdom l c hg, hpol l c hg⟩) c
  · exact fun x hx => hHo E H D l (Xo l) c (Z l c hg) (hN4 l c hg) x ((hsupp l c hg x).1 hx)
  · exact hSt E H D l (Xo l) c _ (T l c hg) φ htw (hpol l c hg)
  · exact hTr E H D l l₂ _ _ c c₂ _ _ (T l c hg) (T l₂ c₂ hg₂) φ b h1 htw rfl (hpol l c hg) (hpol l₂ c₂ hg₂) hl hb
end GlobalTheory.TorRef
