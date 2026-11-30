-- Prove2me | solution 1 for GlobalTheory.AbelianLetters.TorusRatio.ratio_eq_torus_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:46:54.128312+00:00
-- url     : https://prove2.me/submissions/291d93bd-a48f-4d65-b5f3-f6d99e3c8e8f

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioEqTorusCoordOverOrigin
import Theorems.hex_77.hex_0b.Thm_GlobalTheory_AbelianLetters_TorusRatio_valR_of_corr_one
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_AbelianLetters_TorusRatio_isZero_of_isAdd
import Theorems.hex_67.hex_5e.Thm_GlobalTheory_AbelianLetters_b_nsmul
import Theorems.hex_68.hex_c2.Thm_GlobalTheory_AbelianLetters_valR_of_isPull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor CategoryTheory.MonObj GlobalTheory.AbelianLetters
open GlobalTheory GlobalTheory.AbelianLetters GlobalTheory.AbelianLetters.TorusRatio
namespace GlobalTheory.AbelianLetters.TorusRatio
theorem _root_.solution [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (D : Out.DegPre ℂ)
    (g n : ℕ) (ex : (Fin g → ℂ) → Out.GtPtF D ℂ) (sB : ∀ Tt : Over (Sp ℂ), (Tt ⟶ D.P.A) → Out.GtPt D Tt)
    (hb : ∀ Tt b, (sB Tt b).b = b ^ n)
    (hadd : ∀ Tt b b', Out.GtPt.IsAdd (sB Tt b) (sB Tt b') (sB Tt (b * b')))
    (hpull : ∀ (Tt Tt' : Over (Sp ℂ)) (h : Tt' ⟶ Tt) b, Out.GtPt.IsPull h.left (sB Tt b) (sB Tt' (h ≫ b)))
    (hex : ∀ z z', (ex z).IsAdd (ex z') (ex (z + z'))) :
    (∀ p : Out.GtPtF D ℂ, p.IsZero → IsTorusPt p (fun _ => 1)) ∧
      ∀ u : D.X → (Fin g → ℂ) → ℂ, IsRatio ex n (sB D.P.A (𝟙 _)) u → ∀ (z : Fin g → ℂ) (xv : D.X → ℂ),
        (ex z).b = Out.DegPre.zeroF D ℂ → IsTorusPt (ex ((n : ℂ) • z)) xv → ∀ x, u x z = xv x := by
  refine ⟨fun p hp => ⟨hp.1, fun χ j hj hc => valR_of_corr_one (hp.2 χ) (𝟙 (Sp ℂ)) j hj hc⟩,
    fun u hu z xv hz ht x => ?_⟩
  have hz1 : (ex z).b = 1 := hz
  obtain ⟨J, hJ⟩ := TorusCoord.exists_good' D.P.isLB (Z := Sp ℂ) (IsLocalRing.closedPoint ℂ)
  have hs : (sB (Out.TF (R := ℂ) ℂ) 1).b = (ex ((n : ℂ) • z)).b := by
    rw [hb, b_nsmul hex, hz1]
  let j : Fin 4 → D.P.L.ι := fun k => J (Out.DegPre.gtφ D ℂ (ex ((n : ℂ) • z)).b x k)
  have hj : LB.Coh D.P.L (Out.DegPre.gtφ D ℂ (ex ((n : ℂ) • z)).b x) j := fun _ _ e => congrArg J e
  have hc : ⊤ ≤ LB.wchart D.P.L (Out.DegPre.gtφ D ℂ (ex ((n : ℂ) • z)).b x) j := fun y _ =>
    Set.mem_iInter.2 fun k => by
      obtain rfl : y = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
      exact hJ _
  have h1 := hu x z j hc
  rw [ht.2 x j hj hc] at h1
  have hp := hpull D.P.A (Out.TF (R := ℂ) ℂ) (ex z).b (𝟙 _)
  have ha := hadd (Out.TF (R := ℂ) ℂ) 1 1
  rw [_root_.mul_one] at ha
  have e1 : (ex z).b ≫ 𝟙 D.P.A = 1 := (Category.comp_id _).trans hz1
  rw [e1] at hp
  have h2 := valR_of_isPull (A := ℂ) (p := (Out.TF (R := ℂ) ℂ).hom) hp x j
  have h3 := valR_of_corr_one (isZero_of_isAdd ((hb _ _).trans (one_pow n)) ha x) (𝟙 (Sp ℂ)) j
    (by rw [hs]; exact hj) (by rw [hs]; exact hc)
  have h4 := h2.symm.trans h3
  exact ((congrArg (u x z * ·) h4).trans (_root_.mul_one _)).symm.trans h1.symm
end GlobalTheory.AbelianLetters.TorusRatio
