-- Prove2me | solution 2 for GlobalTheory.SiegelComparison.siegelCompare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:15:27.157581+00:00
-- url     : https://prove2.me/submissions/db84db6b-69f4-4227-87b4-acc315ceef31

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_25.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GoodPullback
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfSemilocalDedekindOfBirational
import Definitions.hex_39.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrimeToPartLevelExistsUniqueMono
import Definitions.hex_d5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MonoOfUnramifiedOfPoints
import Definitions.hex_03.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsClosedImmersionRestrict
import Definitions.hex_ee.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusFiniteEtale
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteLiftRestrict
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelDataPullbackOfLevelMap
import Definitions.hex_e6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelsSiegelFamilyComparison
import Theorems.hex_e2.hex_e2.Thm_GlobalTheory_SiegelComparison_exists_pull
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_SiegelComparison_exists_section
import Theorems.hex_bf.hex_11.Thm_GlobalTheory_SiegelComparison_exists_cancel
import Theorems.hex_ff.hex_5c.Thm_GlobalTheory_SiegelComparison_exists_square
import Theorems.hex_e8.hex_3d.Thm_GlobalTheory_SiegelComparison_exists_levelImage
import Theorems.hex_72.hex_a4.Thm_GlobalTheory_SiegelComparison_exists_int_mul_mem
import Theorems.hex_03.hex_36.Thm_GlobalTheory_SiegelComparison_section_comp
import Theorems.hex_df.hex_32.Thm_GlobalTheory_SiegelComparison_eq_comp_section
import Theorems.hex_20.hex_41.Thm_GlobalTheory_SiegelComparison_comp_section
import Theorems.hex_1d.hex_66.Thm_GlobalTheory_AbelianLocusCover_abelianLocus_finite_etale
import Theorems.hex_5b.hex_46.Thm_GlobalTheory_AbelianLocusMap_exists_finite_map
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_4c.hex_52.Thm_GlobalTheory_Models_good_pullback
import Theorems.hex_31.hex_47.Thm_GlobalTheory_Models_primeToPart_spec
import Theorems.hex_68.hex_73.Thm_GlobalTheory_SiegelDataPull_siegData_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_9e.hex_dd.Thm_GlobalTheory_etale_coeff_adjoin_zeta
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.SiegelComparison
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.SiegelComparison
theorem _root_.solution : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ p : ℕ, p.Prime → p ≠ n → n.Prime → (∃ e, N = n ^ e) → ∃ Ag : SiegelFamily (Module.finrank ℚ E / 2 * (D.p + D.q)) p N, ∀ (W : ValuationSubring ℂ) (l₀ : Level H) (B : BaseModel T l₀) (l l₁ : Level H) (c : Coeff l) (c₁ : Coeff l₁) (Y : Model (Xo l) c (c.V W).subtype) (Y₁ : Model (Xo l₁) c₁ (c₁.V W).subtype) (b : c.V W →+* c₁.V W) (z : ZP p N →+* c₁.V W) (π : Y₁.X ⟶ Y.X), (p : ℂ) ∈ W.nonunits → IsPrimeToPart l₀ l p → n.Coprime l.M → IsIncl b → (∀ x, (((z x : c₁.V W) : c₁.F) : ℂ) = (x : ℂ)) → l₁.M = l.M → l₁.Mb = l.Mb → l₁.A = Nat.lcm l.A N → c₁.F = c.F ⊔ IntermediateField.adjoin ℚ {zeta N} → Raises B Y → Raises B Y₁ → IsTransition Y Y₁ b π → SiegelCompare Y Y₁ b π Ag z := by
  intro L₁ L₂ L₃ E _ _ _ H D Xo n N T hN₁ p hp hpn hn ⟨e, hN⟩
  obtain ⟨Ag, bas, hbas, hs⟩ := T.sieg p hp hpn
  refine ⟨Ag, fun W l₀ B l l₁ c c₁ Y Y₁ b z π hW hl₀ _ hb hz hM hMb hA hF hR hR₁ htr U U₁ hU hU₁ => ?_⟩
  have hnp : n.Coprime p := (Nat.coprime_primes hn hp).2 hpn.symm
  have hNp : N.Coprime p := hN ▸ hnp.pow_left e
  have hN0 : 0 < N := hN ▸ pow_pos hn.pos e
  obtain ⟨ded, unit, -⟩ := (CoeffRings.coeff_isDedFrac E H l c).2.2.2 p W hp hW
  obtain ⟨ded₁, unit₁, rz₁⟩ := (CoeffRings.coeff_isDedFrac E H l₁ c₁).2.2.2 p W hp hW
  refine ⟨?_, ?_⟩
  · have ab : AbOpen Y.t.G := by
      obtain ⟨_, r, ν, -, -, ⟨a⟩⟩ := hR
      exact (good_pullback L₃.gtBaseChange E H _ _ B.C.t Y.t a.π a.mu B.good).1
    refine AbelianLocusCover.abelianLocus_finite_etale L₁ L₂ L₃ E H D Xo hN₁ l c _ _ Y l₁ c₁ _ _ Y₁ b π N ded ded₁ hb
      (etale_coeff_adjoin_zeta E H l l₁ c c₁ p N W hp hW hNp hN0 hF b hb) ⟨n, e, hn, unit n hnp, hN⟩ hM hMb hA
      (hF ▸ le_sup_left) (fun x => ?_) ab htr U U₁ hU hU₁
    have := c₁.fin
    have := ded.2.1
    obtain ⟨m, y, hm, h⟩ := exists_int_mul_mem (c₁.V W) x
    exact ⟨y, m, Int.cast_ne_zero.2 hm, by rw [map_intCast, map_intCast]; exact h⟩
  obtain ⟨hd, hcop, -⟩ := (primeToPart_spec E H p hp).2.1 l l₀ hl₀
  obtain ⟨b', hb'⟩ := rz₁ n N hnp hN0
    (hF ▸ (le_sup_right : _ ≤ c.F ⊔ IntermediateField.adjoin ℚ {zeta N}) (IntermediateField.mem_adjoin_simple_self ℚ _))
  obtain ⟨f, hf, tU, m₁, m₂, hfin, hlev⟩ := AbelianLocusMap.exists_finite_map L₁ L₂ L₃ E H D Xo n N T hN₁ l₀ B l₁ c₁ _ _
    Y₁ b' U₁ hn.pos ⟨e, hN ▸ dvd_rfl⟩ ⟨hM ▸ hd.1, hMb ▸ hd.2.1, hA ▸ hd.2.2.trans (Nat.dvd_lcm_left _ _)⟩
    (hA ▸ Nat.dvd_lcm_right _ _) (by
      have := unit₁ (n * l₀.M) (Nat.Coprime.mul_left hnp hcop)
      rw [Nat.cast_mul] at this
      exact this) ded₁ hb' hR₁ hU₁
  obtain ⟨f', hf₁, hf₂, hfin⟩ : ∃ f' : U₁.toScheme ⟶ pullback T.sM (spMap b'),
      f' ≫ pullback.fst _ _ = f ∧ f' ≫ pullback.snd _ _ = U₁.ι ≫ Y₁.s ∧ IsFinite f' :=
    ⟨_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, hfin⟩
  obtain ⟨tT, ⟨mT⟩⟩ := exists_pull L₃.cubePull (pullback.fst T.sM (spMap b')) T.tM
  choose levT hlevT using fun x => exists_section mT _ (comp_section (pullback.fst T.sM (spMap b')) (T.lev x))
  choose lev' hlev' using fun x => exists_section m₂ _ (comp_section f (T.lev x))
  obtain ⟨ν', hν'⟩ := exists_cancel mT m₂ f' hf₁
  obtain ⟨w, hw, w₁, w₂⟩ := hs _ (c₁.F.val.toRingHom.comp (c₁.V W).subtype) z b'
    (Subtype.val_injective.comp Subtype.val_injective) hz hb' _ _ _ tT mT levT (IsPullback.of_hasPullback _ _) hlevT
  have hw' : w ≫ pullback.snd _ _ = pullback.snd T.sM (spMap b') := by
    obtain ⟨_, _, _, -, -, -, -, h, -⟩ := hw
    exact h
  have hd := GlobalTheory.SiegelDataPull.siegData_pull E H D _ _ _ _ f' tT tU ν' levT lev' _ p N Ag z bas w (fun x =>
    eq_comp_section mT f' _ _ _ (hlevT x)
      (((Category.assoc _ _ _).trans (congrArg ((lev' x).left ≫ ·) hν')).trans ((hlev' x).trans
        ((congrArg (· ≫ (T.lev x).left) hf₁.symm).trans (Category.assoc _ _ _))))
      (section_comp ν' _)) hw
  rw [hf₂, SiegData, Category.assoc U₁.ι] at hd
  obtain ⟨o, φ, φ₂, o₁, o₂, o₃, o₄, o₅, o₆⟩ := hd
  obtain ⟨q, q₁, q₂⟩ := exists_square m₁
  refine ⟨bas, f' ≫ w, o, φ ≫ m₁.φ, φ₂ ≫ q, hbas, (o₁.comp m₁.cart).congr (Category.id_comp _) rfl, ⟨?_, ?_⟩,
    LBIso.trans o.isLB (pull_isLB (DVR.linComb_isLB _ tU.PP.isLB _ _) _) (pull_isLB (DVR.linComb_isLB _ Y₁.t.PP.isLB _ _) _)
      o₃ (q₂ _ φ₂), fun u j' hj' => ?_, o₅, o₆, inferInstance, fun hM' => ?_⟩
  · rw [Category.assoc, q₁.1, reassoc_of% o₂.1]
  · rw [Category.assoc, q₁.2, reassoc_of% o₂.2]
  · obtain ⟨ν₀, hν₀⟩ := exists_cancel m₁ Y₁.m j' hj'
    have a₁ : ((Y₁.oF.etaA (bas u) ^ (l₁.A / N)).left ≫ ν₀.φ) ≫ m₁.φ =
        (Y₁.oF.etaA (bas u) ^ (l₁.A / N)).left ≫ Y₁.m.φ :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hν₀)
    have a₂ := eq_comp_section m₂ j' _ _ _ (hlev' (bas u)) (hlev (bas u) j' _ hj' a₁) (section_comp ν₀ _)
    refine Eq.trans ?_ a₁
    rw [a₂, ← o₄]
    exact ((Category.assoc _ _ _).trans (congrArg (j' ≫ ·) (Category.assoc _ _ _))).symm
  · have : Module.Free ℤ D.La := Module.Free.of_equiv bas
    have : Module.Finite ℤ D.La := Module.Finite.equiv bas
    have := Ag.qc
    have : Smooth Ag.s := @SmoothOfRelativeDimension.smooth _ _ _ Ag.s Ag.smooth
    have : LocallyOfFiniteType (pullback.snd T.sM (spMap b')) := by rw [← hw']; infer_instance
    have : QuasiCompact (pullback.snd T.sM (spMap b')) := by rw [← hw']; infer_instance
    have hc : l.M'.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hM').symm
    have hc' : (l₁.M * l₁.A).Coprime p := by
      rw [hM, hA]
      exact Nat.Coprime.mul_left (hc.coprime_dvd_left (Nat.dvd_lcm_left _ _))
        ((Nat.Coprime.mul_left (hc.coprime_dvd_left (Nat.dvd_lcm_right _ _)) hNp).coprime_dvd_left
          (Nat.lcm_dvd_mul _ _))
    obtain ⟨XX, u, i, V, t, m, η', ηA', a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃⟩ :=
      exists_levelImage L₁ L₂ L₃ Y₁ ded₁ U₁ hU₁ (unit₁ _ hc') (pullback.snd T.sM (spMap b')) tT
        (MorphismProperty.of_isPullback (P := @IsProper) mT.cart.1 T.MM_ab) f' hf₂ tU m₁ ν'
    exact ⟨XX, u, i ≫ w, V, t, tU, m₁, m, η', ηA', by rw [reassoc_of% a₁], a₂, a₃, a₄, a₅, a₆, a₇, a₈,
      by rw [Category.assoc, hw']; exact a₉, inferInstance,
      MorphismProperty.comp_mem @FormallyUnramified _ _ b₂ w₂, b₃⟩
end GlobalTheory.SiegelComparison
