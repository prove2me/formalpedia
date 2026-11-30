-- Prove2me | solution 1 for GlobalTheory.phi_specialises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:57:44.031466+00:00
-- url     : https://prove2.me/submissions/1ebf332d-47ee-4bfc-bb4b-34e598003180

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PhiRelTransport
import Definitions.hex_2c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PhiSpecialises
import Theorems.hex_73.hex_c3.Thm_GlobalTheory_PhiSpec_exists_phiT
import Theorems.hex_18.hex_b9.Thm_GlobalTheory_PhiSpec_generic_fibre
import Theorems.hex_e7.hex_3c.Thm_GlobalTheory_PhiSpec_line_comm
import Theorems.hex_d3.hex_39.Thm_GlobalTheory_PhiSpec_special_fibre
import Theorems.hex_0e.hex_07.Thm_GlobalTheory_DegPull_exists_pmaps
import Theorems.hex_21.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_y
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_b0.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_phi
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalFnsSt → ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (I : Ideal R) (I' : Ideal R') (φ : R →+* R') (D : DegData R I) (D' : DegData R' I') (hD : IsPullDeg φ D.toPre D'.toPre), ∀ (S : Type) [CommRing S] [IsDomain S] [ValuationRing S] (σ : R →+* S) (F : Type) [Field F] [Algebra (FractionRing R) F] (ιF : S →+* F), Function.Injective ιF → ∀ (ρ : TF (R := R) F ⟶ (Over.mk (specOf σ))), ρ.left = specOf ιF → ∀ (F' : Type) [Field F'] [Algebra (FractionRing R') F'] (π : S →+* F'), IsLocalHom π → (∀ r : R, π (σ r) = algebraMap (FractionRing R') F' (algebraMap R' (FractionRing R') (φ r))) → ∀ (Θ : (DegPre.BF D'.toPre F').left ⟶ ((Over.mk (specOf σ)) ⊗ D.toPre.P.A).left), Θ ≫ (fst (Over.mk (specOf σ)) D.toPre.P.A).left = (fst (TF (R := R') F') D'.toPre.P.A).left ≫ specOf π → Θ ≫ (snd (Over.mk (specOf σ)) D.toPre.P.A).left = (DegPre.prB D'.toPre F').left ≫ (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) → ∀ (k : ℕ), 1 ≤ k → ∀ (gp : GtPt D.toPre (Over.mk (specOf σ))) (p₀ : QkPt D.toPre F k) (p₁ : QkPt D'.toPre F' k), GtPt.IsPullF F ρ.left gp p₀.g → p₁.y = hD.xe.symm p₀.y → p₁.g.b.left ≫ (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) = specOf π ≫ gp.b.left → (∀ χ, Geo.Tor.PMaps hD.w (DegPre.gtφ D'.toPre F' p₁.g.b χ) (DegPre.gtφT D.toPre (Over.mk (specOf σ)) gp.b (hD.xe χ)) DegPre.gtε (p₁.g.s χ) (gp.s (hD.xe χ)) (specOf π)) → ∃ (ν : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p₀.g.b) (DegPre.lineε k))) (ν' : LB.Gen (LB.LinComb D'.toPre.P.L (DegPre.lineφ D'.toPre F' p₁.g.b) (DegPre.lineε k))), ν.IsGen ∧ ν'.IsGen ∧ ∀ (s : Fam D.toPre F k) (s' : Fam D'.toPre F' k) (g : ∀ α, LB.Sec (LB.LinComb D.toPre.P.L (fun i => (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB α i) (DegPre.famε k))), (∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k) (s.s α) (fun i => (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB α i) (DegPre.famε k) (g α) (ρ ▷ D.toPre.P.A).left 1) → (∀ (x : D'.toPre.X) (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D'.toPre F').left) (z : Z) (p : Fin 4 → D.toPre.P.L.ι) (q : Fin 4 → D'.toPre.P.L.ι), (∀ κ, (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) ((DegPre.famφ D'.toPre F' x) κ (r z)) ∈ D.toPre.P.L.U (p κ)) → (∀ κ, (DegPre.famφ D'.toPre F' x) κ (r z) ∈ D'.toPre.P.L.U (q κ)) → Geo.Tor.gs (r ≫ Θ) z (LB.wchart D.toPre.P.L (fun i => (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB (hD.xe x) i) p) ((g (hD.xe x)).f p) = (∏ κ, Geo.Tor.gw hD.w (r ≫ (DegPre.famφ D'.toPre F' x) κ) z (p κ) (q κ) ^ (DegPre.famε k) κ).val * Geo.Tor.gs r z (LB.wchart D'.toPre.P.L (DegPre.famφ D'.toPre F' x) q) ((s'.s x).f q)) → ∃ (s₂ : Fam D.toPre F k) (s₂' : Fam D'.toPre F' k) (g₂ : ∀ α, LB.Sec (LB.LinComb D.toPre.P.L (fun i => (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB α i) (DegPre.famε k))), PhiRel D.toPre F k p₀ ν s s₂ ∧ PhiRel D'.toPre F' k p₁ ν' s' s₂' ∧ (∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k) (s₂.s α) (fun i => (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB α i) (DegPre.famε k) (g₂ α) (ρ ▷ D.toPre.P.A).left 1) ∧ (∀ (x : D'.toPre.X) (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D'.toPre F').left) (z : Z) (p : Fin 4 → D.toPre.P.L.ι) (q : Fin 4 → D'.toPre.P.L.ι), (∀ κ, (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) ((DegPre.famφ D'.toPre F' x) κ (r z)) ∈ D.toPre.P.L.U (p κ)) → (∀ κ, (DegPre.famφ D'.toPre F' x) κ (r z) ∈ D'.toPre.P.L.U (q κ)) → Geo.Tor.gs (r ≫ Θ) z (LB.wchart D.toPre.P.L (fun i => (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB (hD.xe x) i) p) ((g₂ (hD.xe x)).f p) = (∏ κ, Geo.Tor.gw hD.w (r ≫ (DegPre.famφ D'.toPre F' x) κ) z (p κ) (q κ) ^ (DegPre.famε k) κ).val * Geo.Tor.gs r z (LB.wchart D'.toPre.P.L (DegPre.famφ D'.toPre F' x) q) ((s₂'.s x).f q)) := by
  intro hG R R' _ _ _ _ I I' φ D D' hD S _ _ _ σ F _ _ ιF hι ρ hρ F' _ _ π _ hπ Θ hΘ₁ hΘ₂ k _ gp p₀ p₁ hp hy hb hg
  have hT : (TF (R := R') F').hom ≫ Geo.Tor.spMap φ = specOf π ≫ (Over.mk (specOf σ)).hom :=
    (Category.assoc _ _ _).trans
      (((congrArg (jFK (R := R') F' ≫ ·) (Geo.Tor.spMap_comp φ _).symm).trans (Geo.Tor.spMap_comp _ _).symm).trans
        ((congrArg Geo.Tor.spMap (RingHom.ext fun r => (hπ r).symm)).trans (Geo.Tor.spMap_comp _ _)))
  have hb₀ : ρ ≫ gp.b = p₀.g.b := Over.OverMorphism.ext hp.1.symm
  have hk : DVR.cP D.toPre _ p₀.y = gp.b ^ k := by
    have : IsProper D.toPre.P.A.hom := D.toPre.P.isAb.proper
    have hd : IsDominant ρ.left := by
      rw [hρ]
      constructor
      exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ιF).2
        (by rw [(RingHom.injective_iff_ker_eq_bot ιF).1 hι]; exact bot_le)
    have : IsReduced (Over.mk (specOf σ)).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of S)))
    have e : ρ ≫ DVR.cP D.toPre _ p₀.y = ρ ≫ gp.b ^ k := by
      rw [DVR.comp_cP, DVR.cPoint_y, ← hb₀]
      exact (map_pow (Geo.Tor.preHom ρ) _ _).symm
    exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated D.toPre.P.A.hom ((Over.w _).trans (Over.w _).symm)
      ρ.left (congrArg (fun q => q.left) e))
  obtain ⟨w, hw⟩ := DVR.exists_gen_of_local (V := S) D.toPre.P.L D.toPre.P.isLB (PhiSpec.lineT D.toPre gp.b)
    (DegPre.lineε k)
  obtain ⟨ν, hν, vν⟩ := Geo.Tor.exists_gen D.toPre.P.isLB (φ' := DegPre.lineφ D.toPre F p₀.g.b)
    (ε' := DegPre.lineε k) (fun U _ h => Finset.prod_congr rfl fun i _ => congrArg (fun q => h q ^ DegPre.lineε k i) (by
      fin_cases i
      · exact congrArg (fun q : TF (R := R) F ⟶ D.toPre.P.A => q.left) (MonObj.comp_one (M := D.toPre.P.A) ρ)
      · exact hp.1.symm))
    (LB.pullGen D.toPre.P.L _ _ w ρ.left) (DVR.pullGen_isGen _ _ _ _ hw _)
  obtain ⟨ν', hν', pm⟩ := DegPull.exists_pmaps ((Geo.Tor.isGen_iff hD.w).1 hD.w_gen) D.toPre.P.isLB D'.toPre.P.isLB
    (specOf π) (PhiSpec.line_comm hD hT hb) w hw
  refine ⟨ν, ν', hν, hν', fun s s' g hs hs' => ?_⟩
  obtain ⟨s₂, H⟩ := DVR.exists_phi hG p₀ ν hν D.tau_bimult s
  obtain ⟨s₂', H'⟩ := DVR.exists_phi hG p₁ ν' hν' D'.tau_bimult s'
  obtain ⟨g₂, HT⟩ := PhiSpec.exists_phiT p₀.y gp hk w hw g
  exact ⟨s₂, s₂', g₂, (DVR.phiRel_iff hG p₀ ν hν _ _).2 H, (DVR.phiRel_iff hG p₁ ν' hν' _ _).2 H',
    PhiSpec.generic_fibre gp ρ p₀ hp w ν
      (fun Z r z J hJ => (vν Z r z J hJ).trans (Geo.Tor.val_pull hJ _ _ _)) s s₂ g g₂ H HT hs,
    PhiSpec.special_fibre hD hT hΘ₁ hΘ₂ hG p₀.y gp p₁ hy hb hg w ν' pm g g₂ s' s₂' hs' HT H'⟩
end GlobalTheory
