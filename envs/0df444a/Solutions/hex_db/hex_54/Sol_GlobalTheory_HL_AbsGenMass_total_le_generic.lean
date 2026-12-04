-- Prove2me | solution 1 for GlobalTheory.HL.AbsGenMass.total_le_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:16.063942+00:00
-- url     : https://prove2.me/submissions/33e6d522-7007-4491-bf0b-c3aa887f582d

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_9c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnesses
import Definitions.hex_97.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetFrameClassProperties
import Definitions.hex_71.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerStabilizersCommensurableVolume
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTerms
import Definitions.hex_b2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryActsOnTerms
import Definitions.hex_51.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Equality
import Definitions.hex_cb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalLeGeneric
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumTransversalEqTsumOrbitQuotientGeneral
import Definitions.hex_f8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfStabilizerSmulEqConj
import Definitions.hex_a8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumOrbitNormaliser
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassOrbitClass
import Definitions.hex_da.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportUnitaryMassStatement
import Definitions.hex_cc.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairCoordinatesTransportInnerDataStatement
import Definitions.hex_f3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinatesStatement
import Definitions.hex_ca.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespondStatement
import Definitions.hex_0d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairAmplitudeMassRepsEqOrbitsStatement
import Definitions.hex_a6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsWtEqMulNuStatement
import Definitions.hex_a1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairTsumRepsEqConstMulOrbitsStatement
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCardStatement
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTotalMassLeGenericMass
import Theorems.hex_18.hex_c7.Thm_GlobalTheory_HL_AbsGenMass_fr_eq
import Theorems.hex_d1.hex_cc.Thm_GlobalTheory_HL_AbsGenMass_sum_eq_mass
import Theorems.hex_22.hex_b8.Thm_GlobalTheory_HL_AbsGenMass_exists_wt_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CardQuotientPow_main
import Theorems.hex_75.hex_a5.Thm_GlobalTheory_FlagUnipotent_main
import Theorems.hex_c5.hex_40.Thm_GlobalTheory_FrameAct_stabiliser_acts_on_terms
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_FrameGram_main
import Theorems.hex_b0.hex_2d.Thm_GlobalTheory_FrameLevel_main
import Theorems.hex_c5.hex_55.Thm_GlobalTheory_HL_ComplAct_main
import Theorems.hex_df.hex_56.Thm_GlobalTheory_HL_CoordDatum_grp_apply
import Theorems.hex_82.hex_30.Thm_GlobalTheory_HL_CoordDatum_transport
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HL_CoordExist_exists_coord
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_9a.hex_ba.Thm_GlobalTheory_HL_CoordMass_transport
import Theorems.hex_2a.hex_4e.Thm_GlobalTheory_HL_CoordUnip_grp_apply
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_24.hex_bf.Thm_GlobalTheory_HL_DatumStab_main
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_HL_FrameClass_frame_classes
import Theorems.hex_34.hex_92.Thm_GlobalTheory_HL_FrameClass_smul_cls
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_HL_FrameStabLat_main
import Theorems.hex_92.hex_01.Thm_GlobalTheory_HL_FrameTuple_main
import Theorems.hex_3f.hex_73.Thm_GlobalTheory_HL_GenMass_total_le_generic
import Theorems.hex_15.hex_ff.Thm_GlobalTheory_HL_GoodPlace_equality
import Theorems.hex_8d.hex_67.Thm_GlobalTheory_HL_HermJacobian_exists_coord
import Theorems.hex_a8.hex_63.Thm_GlobalTheory_HL_MassOrbit_mass_orbit_class
import Theorems.hex_92.hex_4f.Thm_GlobalTheory_HL_StabConj_main
import Theorems.hex_b6.hex_7c.Thm_GlobalTheory_IntClsCount_main
import Theorems.hex_27.hex_f5.Thm_GlobalTheory_InvH_amp_mass_smul
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_OrbitDenom_main
import Theorems.hex_c5.hex_42.Thm_GlobalTheory_PowMulMemOrder_main
import Theorems.hex_43.hex_3e.Thm_GlobalTheory_PowSmulMem_main
import Theorems.hex_ca.hex_a2.Thm_GlobalTheory_QuotientCardinality_main
import Theorems.hex_5e.hex_4d.Thm_GlobalTheory_T_framePairCoordinates_localHeight_eq_residueCard
import Theorems.hex_9a.hex_71.Thm_GlobalTheory_T_hermitianFramePair_amplitude_mass_reps_eq_orbits
import Theorems.hex_6a.hex_64.Thm_GlobalTheory_T_hermitianFramePair_tsum_reps_eq_const_mul_orbits
import Theorems.hex_ea.hex_55.Thm_GlobalTheory_T_isTerm_and_om_eq_of_coord_isTermOver
import Theorems.hex_b2.hex_5f.Thm_GlobalTheory_ThickLevel_main
import Theorems.hex_e3.hex_25.Thm_GlobalTheory_ThickOrbit_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.AbsGenMass
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : LocNG.FPair H r} {S : Frames M.L r k}
namespace GlobalTheory.HL.AbsGenMass
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), 4 * r + 7 ≤ k → Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → ∀ (R : LocNG.Reps P) (d0 d₁ : LocNG.Datum P) (t₁ : Term V M r), LocNG.IsTermOver P d₁ t₁ → ∀ Cl : Term V M r → Prop, (∀ t, Cl t ↔ ∃ s ∈ P.St, ∃ A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, (∀ i j, A i j ∈ M.L.O ∧ A' i j ∈ M.L.O ∧ ∃ c ∈ M.L.O, A' i j - A i j = algebraMap F E (LocNG.theta M) * c) ∧ (∀ i j, j < i → A i j = 0 ∧ A' i j = 0) ∧ (∀ i, A i i = 1 ∧ A' i i = 1) ∧ (∀ j, t.f j = ∑ i, A i j • s (t₁.f i)) ∧ ∀ j, t.f' j = ∑ i, A' i j • s (t₁.f' i)) → ∀ g : ℝ≥0∞, g = ∑' d : R.RD, ENNReal.ofReal (LocNG.Datum.wt d0 d.1) * ∑' t : {t // t ∈ R.RT d.1 ∧ ¬ LocNG.BBne (H := H) t ∧ Cl t}, ENNReal.ofReal (LocNG.mu P t.1) → g ≠ ⊤ ∧ LocNG.nn R d0 ≤ ENNReal.ofReal (8 * P.Hp ^ (9 * (r + 1) ^ 2 + 2 * (2 * r + 2))) * g ∧ (P.PrimeTo → LocNG.nn R d0 = g) ∧ ((∃ t', LocNG.IsTermOver P d0 t') → g ≠ 0) := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hk hrank hrel R d0 d₁ t₁ ht₁ Cl hCl g hg
  have := hM.loc
  have := hM.char0
  obtain ⟨S, ⟨c⟩⟩ := GlobalTheory.HL.CoordExist.exists_coord M hM H r k P hrank hrel
  have T22 := GlobalTheory.T.isTerm_and_om_eq_of_coord_isTermOver M hM H r k P S c
  have T23 := GlobalTheory.T.hermitianFramePair_amplitude_mass_reps_eq_orbits M hM H r k P S c
  have T28 := GlobalTheory.T.framePairCoordinates_localHeight_eq_residueCard M hM H r k P S c
  have TR := GlobalTheory.HL.CoordUnip.transport M hM H r k P S c
  have h₁ : S.IsTerm (c.dat d₁) (c.lat t₁.abelian₂) := (T22.1 d₁ t₁ ht₁).1
  obtain ⟨κ, -, hκ⟩ := GlobalTheory.T.hermitianFramePair_tsum_reps_eq_const_mul_orbits M hM H r k P S c R d0
  obtain ⟨Qd, hQd⟩ : ∃ Qd : S.Datum → Submodule M.L.O S.V → Prop, Qd = fun δ Λ =>
      S.BBzero δ Λ ∧ ∃ s ∈ S.St, S.Fr δ Λ = s • S.Fr (c.dat d₁) (c.lat t₁.abelian₂) := ⟨_, rfl⟩
  have hvan : ∀ (δ : S.Datum) (Q : Submodule M.L.O S.V → Prop), (¬ ∃ Λ, S.IsTerm δ Λ) →
      S.mass δ Q = 0 := by
    intro δ Q hδ
    unfold GlobalTheory.HL.Frames.mass
    refine ENNReal.tsum_eq_zero.mpr fun o => ?_
    rw [if_neg]
    exact fun h => hδ ⟨_, h.1⟩
  have hQst : ∀ δ, ∀ s ∈ S.St, ∀ Λ, S.IsTerm δ Λ → Qd δ Λ → Qd δ (s • Λ) := by
    intro δ s hs Λ hΛ hq
    rw [hQd] at hq ⊢
    obtain ⟨hB, s', hs', hF⟩ := hq
    have := GlobalTheory.FrameAct.stabiliser_acts_on_terms M.L r k S δ Λ hΛ s hs
    refine ⟨this.2.2.2.2.2.2.2.1.mpr hB, s * s', mul_mem hs hs', ?_⟩
    rw [this.2.2.2.2.1, hF, mul_smul]
  have hinv1 : ∀ h ∈ S.H0, ∀ δ, S.mass (h • δ) (Qd (h • δ)) = S.mass δ (Qd δ) := by
    intro h hh δ
    refine (GlobalTheory.InvH.amp_mass_smul M.L r k S h hh δ (Qd δ) (Qd (h • δ)) (hQst δ) ?_).2
    intro Λ hΛ
    have := GlobalTheory.HL.ComplAct.main M.L r k S δ Λ hΛ h hh
    simp only [hQd, GlobalTheory.HL.Frames.BBzero, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  have hinv0 : ∀ h ∈ S.H0, ∀ δ, S.mass (h • δ) (fun _ => True) = S.mass δ (fun _ => True) :=
    fun h hh δ => (GlobalTheory.InvH.amp_mass_smul M.L r k S h hh δ _ _ (fun _ _ _ _ _ => trivial)
      (fun _ _ => Iff.rfl)).2
  have hnn : LocNG.nn R d0 = ENNReal.ofReal κ * S.nn := by
    rw [GlobalTheory.HL.Frames.nn, ← hκ (fun δ => S.mass δ (fun _ => True)) hinv0 (fun δ hδ => hvan δ _ hδ)]
    unfold LocNG.nn
    refine tsum_congr fun d => ?_
    rw [(T23 R d.1).2.2.2]
  have hCQ : ∀ d (t : Term V M r), LocNG.IsTermOver P d t →
      ((¬ LocNG.BBne (H := H) t ∧ Cl t) ↔ Qd (c.dat d) (c.lat t.abelian₂)) := by
    intro d t ht
    have hB := (T22.1 d t ht).2.2
    rw [hQd]
    simp only
    rw [fr_eq hM c d t ht, fr_eq hM c d₁ t₁ ht₁]
    refine and_congr (by rw [hB, not_not]) ?_
    rw [hCl t]
    constructor
    · rintro ⟨s, hs, A, A', hA, hlow, hdiag, hf, hf'⟩
      refine ⟨c.grp s, (TR.2.2.2.1 s).mp hs, ?_⟩
      rw [GlobalTheory.HL.FrameClass.smul_cls]
      have hmem : ((fun b => c.e (t.f b)), (fun b => c.e (t.f' b))) ∈
          S.frameCls (fun b => c.grp s (c.e (t₁.f b))) (fun b => c.grp s (c.e (t₁.f' b))) := by
        refine ⟨A, A', fun i j => (hA i j).1, fun i j => (hA i j).2.1, hlow, hdiag, fun i j => ?_,
          fun j => ?_, fun j => ?_⟩
        · obtain ⟨x, hx, hx'⟩ := (hA i j).2.2
          exact ⟨x, hx, by rw [hx', TR.1]⟩
        · simp only [hf j, map_sum, map_smul, GlobalTheory.HL.CoordUnip.grp_apply]
        · simp only [hf' j, map_sum, map_smul, GlobalTheory.HL.CoordUnip.grp_apply]
      exact ((GlobalTheory.HL.FrameClass.frame_classes M.L r k S _ _).2.1 _ hmem).1
    · rintro ⟨s', hs', heq⟩
      obtain ⟨s, rfl⟩ := c.grp.surjective s'
      have hs : s ∈ P.St := (TR.2.2.2.1 s).mpr hs'
      rw [GlobalTheory.HL.FrameClass.smul_cls] at heq
      have hmem := (GlobalTheory.HL.FrameClass.frame_classes M.L r k S
        (fun b => c.e (t.f b)) (fun b => c.e (t.f' b))).1
      rw [heq] at hmem
      obtain ⟨A, A', hA, hA', hlow, hdiag, hcong, hf, hf'⟩ := hmem
      refine ⟨s, hs, A, A', fun i j => ⟨hA i j, hA' i j, ?_⟩, hlow, hdiag, fun j => ?_, fun j => ?_⟩
      · obtain ⟨x, hx, hx'⟩ := hcong i j
        exact ⟨x, hx, by rw [hx', TR.1]⟩
      · apply c.e.injective
        have := hf j
        simp only [GlobalTheory.HL.CoordUnip.grp_apply] at this
        rw [this, map_sum]
        simp only [map_smul]
      · apply c.e.injective
        have := hf' j
        simp only [GlobalTheory.HL.CoordUnip.grp_apply] at this
        rw [this, map_sum]
        simp only [map_smul]
  obtain ⟨G, hG⟩ : ∃ G : ℝ≥0∞, G = ENNReal.ofReal (S.wC (S.Fr (c.dat d₁) (c.lat t₁.abelian₂))) *
      (S.sumData fun δ => S.nT δ (S.Fr (c.dat d₁) (c.lat t₁.abelian₂)) fun Λ => S.BBzero δ Λ) := ⟨_, rfl⟩
  obtain ⟨hpos, hfin, hle, heq1⟩ :=
    GlobalTheory.HL.GenMass.total_le_generic M.L r k S hk (c.dat d₁) (c.lat t₁.abelian₂) h₁ G hG
  have hg' : g = ENNReal.ofReal κ * G := by
    rw [hg]
    have hsum : ∀ d : R.RD, ENNReal.ofReal (LocNG.Datum.wt d0 d.1) *
        (∑' t : {t // t ∈ R.RT d.1 ∧ ¬ LocNG.BBne (H := H) t ∧ Cl t}, ENNReal.ofReal (LocNG.mu P t.1)) =
        ENNReal.ofReal (LocNG.Datum.wt d0 d.1) * (fun δ => S.mass δ (Qd δ)) (c.dat d.1) := by
      intro d
      rw [sum_eq_mass hM c R d.1 _ (Qd (c.dat d.1)) (hQst _) (hCQ d.1)]
    rw [tsum_congr hsum, hκ (fun δ => S.mass δ (Qd δ)) hinv1 (fun δ hδ => hvan δ _ hδ), hG]
    congr 1
    have hφ : (fun δ => S.mass δ (Qd δ)) = fun δ => ENNReal.ofReal (S.wC (S.Fr (c.dat d₁) (c.lat t₁.abelian₂))) *
        S.nT δ (S.Fr (c.dat d₁) (c.lat t₁.abelian₂)) (fun Λ => S.BBzero δ Λ) := by
      funext δ
      rw [hQd]
      exact GlobalTheory.HL.MassOrbit.mass_orbit_class M.L r k S _ _ h₁ δ
    rw [hφ]
    unfold GlobalTheory.HL.Frames.sumData
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun o => ?_
    ring
  have hPS : P.Hp = S.Hp := T28.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  · rw [hnn, hg', hPS]
    calc ENNReal.ofReal κ * S.nn
        ≤ ENNReal.ofReal κ * (ENNReal.ofReal (8 * S.Hp ^ (9 * (r + 1) ^ 2 + 2 * (2 * r + 2))) * G) :=
          by gcongr
      _ = ENNReal.ofReal (8 * S.Hp ^ (9 * (r + 1) ^ 2 + 2 * (2 * r + 2))) * (ENNReal.ofReal κ * G) :=
          mul_left_comm _ _ _
  · intro hpt
    obtain ⟨hgg, hv, hD⟩ := T28.2.2 hpt
    have hHp : S.Hp = 1 := (GlobalTheory.HL.GoodPlace.equality M.L r k S hk hgg hv hD).2.1
    rw [hnn, hg', heq1 hHp]
  · rintro ⟨t', ht'⟩
    rw [hg']
    refine mul_ne_zero ?_ hpos.ne'
    obtain ⟨dd, hdd, hterm, hwt⟩ := exists_wt_one hM c R d0 t' ht'
    have hex : ∀ h ∈ S.H0, ∀ δ : S.Datum, (∃ Λ, S.IsTerm (h • δ) Λ) ↔ ∃ Λ, S.IsTerm δ Λ := by
      intro h hh δ
      constructor
      · rintro ⟨Λ, hΛ⟩
        have := (GlobalTheory.HL.ComplAct.main M.L r k S _ _ hΛ h⁻¹ (inv_mem hh)).1
        rw [inv_smul_smul] at this
        exact ⟨_, this⟩
      · rintro ⟨Λ, hΛ⟩
        exact ⟨_, (GlobalTheory.HL.ComplAct.main M.L r k S _ _ hΛ h hh).1⟩
    have hind := hκ (fun δ => if ∃ Λ, S.IsTerm δ Λ then (1 : ℝ≥0∞) else 0)
      (fun h hh δ => by simp only [hex h hh δ]) (fun δ hδ => by simp only [hδ, if_false])
    intro hκz
    have hle1 : (1 : ℝ≥0∞) ≤ ∑' d : R.RD, ENNReal.ofReal (LocNG.Datum.wt d0 d.1) *
        (fun δ => if ∃ Λ, S.IsTerm δ Λ then (1 : ℝ≥0∞) else 0) (c.dat d.1) := by
      refine le_trans ?_ (ENNReal.le_tsum ⟨dd, hdd⟩)
      simp [hwt, hterm]
    rw [hind, hκz, zero_mul] at hle1
    exact absurd hle1 (by norm_num)
end GlobalTheory.HL.AbsGenMass
