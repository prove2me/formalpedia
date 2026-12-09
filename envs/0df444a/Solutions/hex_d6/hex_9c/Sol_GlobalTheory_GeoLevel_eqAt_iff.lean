-- Prove2me | solution 1 for GlobalTheory.GeoLevel.eqAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:38:48.762665+00:00
-- url     : https://prove2.me/submissions/2dcd0b61-f5e6-4e79-89e4-0b43c722ab01

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFramedPointOfLevelMove
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevActMemMlat
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevMemCuspA
import Theorems.hex_78.hex_0c.Thm_GlobalTheory_GeoLevel_mu_lift
import Theorems.hex_8e.hex_19.Thm_GlobalTheory_GeoLevel_phiAt_eq
import Theorems.hex_ef.hex_78.Thm_GlobalTheory_GeoLevel_castDict_mu_mul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_08.Thm_GlobalTheory_LevelCusp_actLev_mem_cuspA
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.L2.Pj Formalism.IndefR.FWT
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.GeoLevel
theorem _root_.solution (hR : R.toLevCh.Is A.μ0) (ht : TieIn T R κ v₀) (hpb : T.pb = R.C.P.pb) {i : Fin D.R.m} {Tp : Type}
    {tup : Tp → T0} (O : OMDat T.toCore R i Tp tup) (hL : ActLev (Xo := T.Q.Xo ((i : ℕ) + 1)) T.Q.c O.lev2)
    {σ : T.Q.c.F →+* ℂ} (hσ : GoodEmb T.Q.c σ) (hV : T.V ((i : ℕ) + 1) σ = Wc D i) (c : (T.U ((i : ℕ) + 1) σ).Comp → ℂ) :
    EqAt T R κ O σ hV c ↔ ∀ g k, Lev.IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) k →
      ∀ f ∈ T.cuspA ((i : ℕ) + 1) (wtA (κ i)) (κ i).n, ∀ h,
        frameRead T i σ hV c (actLev T.Q.c O.lev2 g f) h = frameRead T i σ hV c f (h * k) := by
  have hmu := ht.laws.muUnit _ (inR i) σ hσ
  have key : ∀ {k : GA D (Wc D i)} {y : T.Q.c.F}, σ y * castDict hV (T.mu ((i : ℕ) + 1) σ) k = 1 → ∀ f f' h,
      (phiAt T i σ hV c f' h = σ y * phiAt T i σ hV c f (h * k) ↔ frameRead T i σ hV c f' h = frameRead T i σ hV c f (h * k)) := by
    intro k y hy f f' h
    have h0 : castDict hV (T.mu ((i : ℕ) + 1) σ) h ≠ 0 := norm_ne_zero_iff.1 ((hmu.2.1 _).trans_ne one_ne_zero)
    rw [phiAt_eq, phiAt_eq, castDict_mu_mul hmu.1, ← mul_assoc, mul_left_comm (σ y), hy, mul_one, mul_right_inj' h0]
  constructor
  · intro H g k hk f hf h
    obtain ⟨y, hy, hy'⟩ := mu_lift hR ht hpb i hσ hV hk
    obtain ⟨-, z, hz, hz'⟩ := H g k hk f hf
    obtain rfl : z = y := (algebraMap T.Q.c.F D.what₂.LL).injective
      (D.what₂.embLL.injective (hz.trans ((Units.coe_prod _ _).symm.trans hy.symm)))
    exact (key hy' _ _ h).1 (hz' h)
  · intro H g k hk f hf
    obtain ⟨y, hy, hy'⟩ := mu_lift hR ht hpb i hσ hV hk
    exact ⟨actLev_mem_cuspA ht.laws.toLawsM (inR i) hL (κ i) g hf, y, hy.trans (Units.coe_prod _ _),
      fun h => (key hy' _ _ h).2 (H g k hk f hf h)⟩
end GlobalTheory.GeoLevel
