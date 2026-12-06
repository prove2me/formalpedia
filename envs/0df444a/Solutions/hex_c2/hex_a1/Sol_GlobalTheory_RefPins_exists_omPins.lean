-- Prove2me | solution 1 for GlobalTheory.RefPins.exists_omPins
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:08:33.638672+00:00
-- url     : https://prove2.me/submissions/f6ec0ca6-0706-4563-84be-d6c62f0587ab

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_10.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFirstOfSecond
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_41.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoeffExtRationalFormsValuesField
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelAtEachIndex
import Definitions.hex_2e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawOfSquaresSelfDualSplitLattice
import Definitions.hex_94.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarmonicCoefficientMapAtWeights
import Definitions.hex_5e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNumberFieldHeckeCharacterSqrtNormValues
import Definitions.hex_1a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidualCharacterDetValuesMemCoeffField
import Definitions.hex_6c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionFramedPointsIsAction
import Definitions.hex_4d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPlaceDatumOverNumberField
import Definitions.hex_ea.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSideOfModels
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReferenceTupleThetaComparisonNormalisedDat
import Theorems.hex_c3.hex_9b.Thm_Formalism_L2_NTheta_odd_r
import Theorems.hex_66.hex_ea.Thm_GlobalTheory_AdelicSide_exists_thAd_of_models
import Theorems.hex_1b.hex_a5.Thm_GlobalTheory_ClassTieCompare_exists_epIs_iff
import Theorems.hex_0f.hex_f7.Thm_GlobalTheory_CoefMapRecord_exists_io_record
import Theorems.hex_79.hex_73.Thm_GlobalTheory_CoverHalf_eq_prod_of_squarefree
import Theorems.hex_04.hex_5a.Thm_GlobalTheory_CoverHalf_exists_half_of_laws
import Theorems.hex_a7.hex_40.Thm_GlobalTheory_CoverHalf_prod_map_le_iff
import Theorems.hex_45.hex_8a.Thm_GlobalTheory_CoverHalf_squarefree_span_g
import Theorems.hex_ad.hex_6b.Thm_GlobalTheory_LawOfSquares_law_of_squares
import Theorems.hex_be.hex_c1.Thm_GlobalTheory_LevelActAnyField_actLaws_of_action_mod
import Theorems.hex_cb.hex_e2.Thm_GlobalTheory_LevelActAnyField_latEmb_cast
import Theorems.hex_8d.hex_73.Thm_GlobalTheory_LevelActAnyField_mem_of_half
import Theorems.hex_54.hex_e1.Thm_GlobalTheory_LevelActAnyField_mul_on_half
import Theorems.hex_94.hex_0c.Thm_GlobalTheory_LevelAction_latEmb_iotaW
import Theorems.hex_87.hex_e6.Thm_GlobalTheory_LevelCover_exists_deltaDat_isLev
import Theorems.hex_60.hex_11.Thm_GlobalTheory_Mem_PlaceVal_exists_ext_VV
import Theorems.hex_52.hex_29.Thm_GlobalTheory_RationalValues_placeEx_of_type_mem
import Theorems.hex_3a.hex_b4.Thm_GlobalTheory_RationalValues_type_mem
import Theorems.hex_60.hex_cd.Thm_GlobalTheory_RefPins_chiVal_of_tie
import Theorems.hex_9d.hex_d8.Thm_GlobalTheory_RefPins_exists_BIs
import Theorems.hex_5b.hex_4d.Thm_GlobalTheory_RefPins_exists_coeff_rows
import Theorems.hex_b5.hex_6c.Thm_GlobalTheory_RefPins_exists_levIs
import Theorems.hex_3a.hex_29.Thm_GlobalTheory_RefPins_exists_phi_of_empty
import Theorems.hex_99.hex_52.Thm_GlobalTheory_RefPins_exists_unf_one
import Theorems.hex_23.hex_64.Thm_GlobalTheory_RefPins_places_ref
import Theorems.hex_7e.hex_80.Thm_GlobalTheory_SplitReps_exists_repsR_repsCov
import Theorems.hex_3d.hex_91.Thm_GlobalTheory_TupleCover_exists_xi
import Theorems.hex_92.hex_b0.Thm_GlobalTheory_TupleCover_iotaOK_and_frame
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Module
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Top
variable (T : CoreJ D)
end Top
end Formalism.IndefR.FWT
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Collected
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
end Collected
end Formalism.IndefR.FWT
end
end
section
noncomputable section
namespace GlobalTheory.LevelActFromLevel
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem actLev_of_levIs : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) , R.toLevCh.Is A.μ0 → LawsJ T → T.pb = R.C.P.pb → ∀ (i : Fin D.R.m) (c' : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff T.Q.l) (lev : G → (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La), LevIs R i (iotaW T i) T.Q.l.M (Mfr T.Q.l) lev → ActLev (Xo := T.Q.Xo ((i : ℕ) + 1)) c' (fun g => (lev g, (LinearMap.id : (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (T.Q.Dw ((i : ℕ) + 1)).La))) := by
  intro D G _ _ Pl0 T0 A T _ R hL hT hO i c' lev hlev
  have hj : InR D ((i : ℕ) + 1) := ⟨Nat.le_add_left _ _, i.2⟩
  have hpq : 1 ≤ (T.Q.Dw ((i : ℕ) + 1)).p + (T.Q.Dw ((i : ℕ) + 1)).q := by
    have h1 := (hT.pins.2.2.2 _ hj).1
    have h2 := D.R.m_add_three_le_k
    rw [h1]
    simp only [Ranks.sigW]
    omega
  have hA : T.Q.l.A.Coprime T.Q.l.M := by rw [hT.pins.2.1.2]; exact Nat.coprime_one_left _
  have hprod := T.Q.l.prod
  have hMb : T.Q.l.Mb = ∏ PP ∈ R.Pg, PP.asIdeal := by
    refine GlobalTheory.CoverHalf.eq_prod_of_squarefree ?_ _ fun PP => ?_
    · rw [hT.pins.2.1.1] at hprod
      exact (hprod ▸ GlobalTheory.CoverHalf.squarefree_span_g D : Squarefree (T.Q.l.Mb * _)).of_mul_left
    · rw [hL.Pg, hT.half.2, GlobalTheory.CoverHalf.prod_map_le_iff, hO]
      rfl
  have hι : LatEmb (Wc D i) (iotaW T i) := by
    obtain ⟨hr, _, _, _, _, _, _, h, _⟩ := hT.adPin _ hj _ T.good_σ₀
    exact GlobalTheory.LevelActAnyField.latEmb_cast (hT.spaceW _ hj _ T.good_σ₀) hr (rank_Wc i) _ h
  have hM : T.Q.l.M ≠ 0 := by have := T.Q.l.three_le; omega
  obtain ⟨h1, hm⟩ := GlobalTheory.LevelActAnyField.mul_on_half (hL.βW i) (R.datWp i R.triv) (rank_Wc i) (J := Mfr T.Q.l)
    (hMb ▸ hprod) hM hι R.eG.toMonoidHom lev hlev
  exact GlobalTheory.LevelActAnyField.actLaws_of_action_mod hpq hA _ c' lev
    (GlobalTheory.LevelActAnyField.mem_of_half (lev 1 - LinearMap.id) h1)
    fun g g' => GlobalTheory.LevelActAnyField.mem_of_half (lev (g * g') - lev g ∘ₗ lev g') (hm g g')
end GlobalTheory.LevelActFromLevel
end
end
section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RefPins
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
variable (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
set_option maxHeartbeats 2000000
theorem exists_pins_ref (hR : PreChar R) (hv : Formalism.L2.Host.ValLL D R.C) (ht : TieIn T R κ v₀) (hpb : T.pb = R.C.P.pb)
    (hG : QGuard R) (i : Fin D.R.m) (hV : VStd D i) :
    ∃ O : OMDat T.toCore R i Unit (fun _ => A.μ0), O.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange ∧
      O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0) := by
  have hT := ht.laws
  have hL := hR.lev
  have hQ := places_ref R hL
  have hj : InR D ((i : ℕ) + 1) := inR i
  have hodd : Odd ((T.Q.Dw ((i : ℕ) + 1)).p + (T.Q.Dw ((i : ℕ) + 1)).q) := by
    obtain ⟨e1, e2, -⟩ := hT.pins.2.2.2 _ (inR i)
    have h5 := Formalism.L2.NTheta.odd_r D.R
    have h6 := i.2
    have h7 := D.R.m_add_three_le_k
    rw [e1, e2]
    convert h5 using 1
    simp only [Ranks.sigW, Ranks.r]
    omega
  have hpos : 1 ≤ (T.Q.Dw ((i : ℕ) + 1)).p + (T.Q.Dw ((i : ℕ) + 1)).q := hodd.pos
  obtain ⟨c', hF, hle⟩ := exists_coeff_rows T ht.alg hT.pins.2.2.1
  have hLL : ∀ y, D.what₂.embLL y ∈ c'.F := fun y => hF.ge ⟨y, rfl⟩
  obtain ⟨d, -, hI, hl, -, -, hδ, hlv, hnab⟩ :=
    GlobalTheory.LevelCover.exists_deltaDat_isLev _ _ _ _ (T.Q.Xo ((i : ℕ) + 1)) c' hpos (Vc D i).rank 1 ⊤ T.Q.l
      (T.Q.Xo ((i : ℕ) + 1)) c' rfl ⟨dvd_rfl, le_rfl, dvd_rfl⟩ (Nat.mul_one _).symm (Nat.coprime_one_left _)
      (Ideal.mul_top _).symm (top_sup_eq _)
  have hA : d.l₂.A = 1 := (congrArg (·.A) hl).trans hT.pins.2.1.2
  have hσ : GoodEmb T.Q.c (sOv T.toCore c' hle) := rfl
  obtain ⟨hio', hx₀⟩ := GlobalTheory.TupleCover.iotaOK_and_frame T hT _ hj _ hσ (Wc D i) (hT.spaceW _ hj _ hσ) (rank_Wc i)
  obtain ⟨U₂, dict₂, hU, hmod, g, e, F, ik, φ', th, hth, hdl, hone⟩ :=
    exists_unf_one d (Wc D i) (rank_Wc i) (iotaW T i) _ hio' hpos hx₀ hA hδ
  obtain ⟨xi, hxi, -, -, hx1⟩ := GlobalTheory.TupleCover.exists_xi D (Wc D i) (R.xi A.μ0) (R.xiH A.μ0) (hL.xi _) 1 one_pos
    ((pow_one _).trans hL.xi_base) (hL.xi_triv _) (hL.xi_tame _)
  have hhalf : HalfIs R A.μ0 T.Q.l.Mb d.I := by
    obtain ⟨_, _, -, h⟩ := GlobalTheory.CoverHalf.exists_half_of_laws T.toCore R hT.toLawsM hL hpb hG A.μ0
    exact ⟨h.1, fun PP hPP => absurd (hQ ▸ hPP) (Finset.notMem_empty _), h.2.2⟩
  let jL : D.what₂.LL →+* c'.F := D.what₂.embLL.codRestrict c'.F hLL
  have hjL : (inC c').comp jL = D.what₂.embLL := RingHom.ext fun _ => rfl
  obtain ⟨gramR, c0R, c0L, htie⟩ := hR.fam.tie
  obtain ⟨c0', hc0⟩ := GlobalTheory.Mem.PlaceVal.exists_ext_VV (W := (R.cV i).W) jL (inC c') hjL (lamV D i) (c0L i)
  have hplace : ∀ (Cl : Type) [Fintype Cl] (h : Cl → GA D (Vc D i)), PlaceEx R i A.μ0 h c0' := fun Cl _ h =>
    GlobalTheory.RationalValues.placeEx_of_type_mem R i jL (inC c') A.μ0 h c0' hR.models.jV htie hc0
      (GlobalTheory.RationalValues.type_mem R i A.μ0 _
        (fun PP hPP x => by
          obtain ⟨y, hy⟩ := chiVal_of_tie T R κ v₀ hL ht i PP hPP x
          exact ⟨jL y, hy⟩)
        fun PP hPP => absurd (hQ ▸ hPP) (Finset.notMem_empty _))
  obtain ⟨lev, hlev⟩ := exists_levIs T R hL hT hpb i
  obtain ⟨Cl, fCl, h, J', bad, Lh, gam, vol, La, Nc, hrep, hbad, hcl⟩ :=
    GlobalTheory.SplitReps.exists_repsR_repsCov R i (hL.βV i) hV c'.F (T.Q.Xo ((i : ℕ) + 1)) c' (fun _ : Unit => A.μ0) fun _ => d
  choose B hBis using fun t => exists_BIs R hL hv i c'.F hLL (bad t) (hbad t).2.2.2.2
  choose epF hepF using fun t => (GlobalTheory.ClassTieCompare.exists_epIs_iff (n := (Vc D i).rank) (Dw := T.Q.Dw ((i : ℕ) + 1))
    (bad t) (B t)).2 fun L cc g d => GlobalTheory.LawOfSquares.law_of_squares _ _ _ _ hodd L cc g.1 g.2.2 d.1 d.2
  obtain ⟨io, hw, hio⟩ := GlobalTheory.CoefMapRecord.exists_io_record D T.Q hT.pins κ ht.kap i c'
  obtain ⟨φ, hφis⟩ := exists_phi_of_empty R hL hR.thP.vP i hV A.μ0 hQ (iotaW T i) (GlobalTheory.LevelAction.latEmb_iotaW T hT i) c'.F
    hhalf.2.2 (Mfr d.l₂) fun PP hPP c hc => by
    have hM : d.l₂.Mb ≤ PP.asIdeal := by
      rw [hlv.2.2.2.1]
      rcases hPP with hPP | hPP
      · rw [hhalf.1]
        exact Ideal.mul_le_left.trans (Ideal.prod_le_inf.trans (Finset.inf_le hPP))
      · exact Ideal.mul_le_right.trans (hhalf.2.1 PP hPP)
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ T.Q.H.bar.surjective).1 hc
    refine ⟨b, hM hb, ?_⟩
    change _ = star ((T.Q.H.bar b : 𝓞 D.host.E) : D.host.E)
    rw [T.Q.H.bar_eq]
    exact (star_star _).symm
  choose thAd hth' using fun t => GlobalTheory.AdelicSide.exists_thAd_of_models D G Pl0 T0 A _ R hR.models i A.μ0 _ _ c0' _ (h t) _
    (hrep t).1.2.2.1 (hrep t).1.2.2.2.2.2.1 (v₀ i (sg0 D A))
  have hact := fun c => GlobalTheory.LevelActFromLevel.actLev_of_levIs D G Pl0 T0 A T R hL hT hpb i c lev hlev
  refine ⟨{ c' := c', hle := hle, jL := jL, hV := hT.spaceW _ (inR i) _ rfl, c0' := c0', lev := lev, dδ := fun _ => d, Cl' := Cl,
            bad := bad, Lh := Lh, La := La, Nc := Nc, gam := gam, vol := vol, ep := fun t k => epF t (Lh t k), B := B,
            epF := epF, io := io, hw := hw, φ := fun _ => φ,
            w := fun _ _ q => d.eF.symm (phiHat d.c₂ (fun x => d.eF (φ x)) q),
            U₂ := fun _ => U₂, dict₂ := fun _ => dict₂, xi := fun _ => xi, thAd := thAd,
            Plc := fun t x => ∃ x₀, Place R i A.μ0 (h t) c0' (jVx R i A.μ0 x₀) x }, hF,
    ⟨hjL, hV, ht.hv₀ i _, ⟨gramR, c0R, c0L, htie, hc0⟩, hlev⟩,
    fun t => ⟨⟨h t, J' t, (hrep t).1, hplace _ _, hth' t, fun _ => Iff.rfl⟩, hBis t, hxi, hφis, hhalf⟩,
    ⟨hact _, hact _⟩,
    hbad, hcl, fun t => ⟨fun _ => rfl, hepF t⟩, hio, fun t k q => AlgEquiv.apply_symm_apply _ _, fun _ => ⟨hlv, hA, hnab⟩,
    ⟨1, ⟨1, one_pos, one_pow 1⟩, fun _ => ⟨hU, hmod, g, e, F, ik, φ', th, hth, hdl, fun a γ _ => ?_⟩⟩, fun _ => hmod⟩
  have h1 := hx1 (γ * a)
  rw [pow_one] at h1
  exact (hone a).trans (by rw [h1, Units.val_one, one_mul])
end GlobalTheory.RefPins
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RefPins
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
variable (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec), PreChar R → Formalism.L2.Host.ValLL D R.C → TieIn T R κ v₀ → T.pb = R.C.P.pb → QGuard R → (∀ i, VStd D i) → ∃ (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)), ∀ i, OMPins T R κ v₀ O i := by
  intro D G _ _ Pl0 T0 A T _ R κ v₀ hR hv ht hpb hG hV
  choose O hO using fun i => exists_pins_ref T R κ v₀ hR hv ht hpb hG i (hV i)
  exact ⟨O, hO⟩
