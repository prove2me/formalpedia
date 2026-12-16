-- Prove2me | solution 1 for GlobalTheory.TorRef.PhiNsmul.isPhiDiv_nsmul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:52:55.25915+00:00
-- url     : https://prove2.me/submissions/c7f0eebe-dd60-4c55-b43f-e7193e9eab88

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_c3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorNsmul
import Theorems.hex_ec.hex_be.Thm_GlobalTheory_TorRef_PhiNsmul_evalZ_comb_self
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_AbLaw_Seesaw_exists_mem
import Theorems.hex_d3.hex_cf.Thm_GlobalTheory_CoverGlue_exists_mem
import Theorems.hex_27.hex_4a.Thm_GlobalTheory_FGAbove_exists_mem
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_ed.hex_1c.Thm_GlobalTheory_MulSplit_Descends_exists_mem
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.PhiNsmul
namespace GlobalTheory.TorRef.PhiNsmul
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H)
    (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (φ : InvFun (𝓞 E))
    (D₁ : GlobalTheory.EffCartierData Z.X) (n : ℕ), IsPhiDiv φ Z D₁ → IsPhiDiv (comb n φ 0 φ) Z (D₁.nsmul n) := by
  intro E _ _ _ H D l Xo c O _ β Z φ D₁ u h
  intro W _ _ _ hW ϖ hϖ χ t ht P hχ be hbe hmon
  obtain ⟨n, hn, hI⟩ := h W hW ϖ hϖ χ t ht P hχ be hbe hmon
  refine ⟨u * n, ?_, ?_⟩
  · rw [evalZ_comb_self, ← hn]
    push_cast
    ring
  · obtain ⟨i, hi⟩ := D₁.exists_mem (χ (closedPoint W))
    unfold idlAlong at hI ⊢
    rw [D₁.stalkId_idealSheaf i _ hi, Ideal.map_span, Set.image_singleton] at hI
    rw [(D₁.nsmul u).stalkId_idealSheaf i _ hi, Ideal.map_span, Set.image_singleton]
    change Ideal.span {(Scheme.stalkClosedPointTo χ).hom ((Z.X.presheaf.germ _ _ hi).hom (D₁.f i ^ u))} = _
    rw [map_pow, map_pow, ← Ideal.span_singleton_pow, hI, Ideal.span_singleton_pow, ← pow_mul, mul_comm]
end GlobalTheory.TorRef.PhiNsmul
