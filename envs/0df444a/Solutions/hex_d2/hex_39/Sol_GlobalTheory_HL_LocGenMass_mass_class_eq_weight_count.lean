-- Prove2me | solution 1 for GlobalTheory.HL.LocGenMass.mass_class_eq_weight_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:09.878319+00:00
-- url     : https://prove2.me/submissions/4a189e36-0fba-46eb-9a2e-24d9a0d8f36a

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTotalMassLeGenericMass
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassOrbitClass
import Definitions.hex_a5.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverRelationUniqueness
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespond
import Definitions.hex_f9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCard
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportUnitaryMass
import Definitions.hex_8b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameClassesTotalWeightLe
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandard
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_fb.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassClassEqWeightCount
import Theorems.hex_71.hex_2c.Thm_GlobalTheory_HL_LocGenMass_frames_in_class
import Theorems.hex_1c.hex_9f.Thm_GlobalTheory_HL_LocGenMass_relift
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_40.Thm_GlobalTheory_FrameAct_stabiliser_acts_on_terms
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_GramCount_Prim_map
import Theorems.hex_18.hex_c7.Thm_GlobalTheory_HL_AbsGenMass_fr_eq
import Theorems.hex_d1.hex_cc.Thm_GlobalTheory_HL_AbsGenMass_sum_eq_mass
import Theorems.hex_df.hex_56.Thm_GlobalTheory_HL_CoordDatum_grp_apply
import Theorems.hex_82.hex_30.Thm_GlobalTheory_HL_CoordDatum_transport
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HL_CoordExist_exists_coord
import Theorems.hex_78.hex_39.Thm_GlobalTheory_HL_CoordHeight_height_eq
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_9a.hex_ba.Thm_GlobalTheory_HL_CoordMass_transport
import Theorems.hex_48.hex_d0.Thm_GlobalTheory_HL_CoordTermWt_terms_correspond
import Theorems.hex_12.hex_17.Thm_GlobalTheory_HL_CoordTerm_isTermW_iff
import Theorems.hex_2a.hex_4e.Thm_GlobalTheory_HL_CoordUnip_grp_apply
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_HL_FrameClass_frame_classes
import Theorems.hex_8d.hex_67.Thm_GlobalTheory_HL_HermJacobian_exists_coord
import Theorems.hex_a8.hex_63.Thm_GlobalTheory_HL_MassOrbit_mass_orbit_class
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_HL_PairingClass_mem_class_iff
import Theorems.hex_75.hex_76.Thm_GlobalTheory_HL_TermBasic_term_basic
import Theorems.hex_09.hex_8b.Thm_GlobalTheory_HL_TotalWeight_sumCls_one_le
import Theorems.hex_64.hex_9b.Thm_GlobalTheory_HL_WitIndep_witness_independence
import Theorems.hex_9f.hex_bc.Thm_GlobalTheory_HL_volSt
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
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.LocGenMass
namespace GlobalTheory.HL.LocGenMass
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), 4 * r + 7 ≤ k → Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → ∀ (R : LocNG.Reps P) (d0 : LocNG.Datum P), ∀ (f f' : Fin (r + 1) → V), (∃ n ∈ P.A.N, f = fun b => n (P.A.f b)) → (∃ n' ∈ P.B.N, f' = fun b => n' (P.B.f b)) → ∀ (Y0 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (c1 : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) E)), c1 = {Y | ∃ A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, ((∀ a b, b < a → A a b = 0) ∧ (∀ a, A a a = 1) ∧ ∀ a b, A a b ∈ M.L.O) ∧ ((∀ a b, b < a → A' a b = 0) ∧ (∀ a, A' a a = 1) ∧ ∀ a b, A' a b ∈ M.L.O) ∧ (∀ a b, A a b - A' a b ∈ Submodule.span M.L.O {algebraMap F E (LocNG.theta M)}) ∧ Y = (A.transpose.map M.L.cj) * Y0 * A'} → H.Zhat f f' ∈ c1 → (∃ (d : LocNG.Datum P) (t : Term V M r), LocNG.IsTermOver P d t ∧ H.Zhat t.f t.f' ∈ c1) → ∃ w : ℝ, 0 < w ∧ w ≤ P.Hp ^ (3 * (r + 1) ^ 2) ∧ (∑' d : R.RD, ENNReal.ofReal (LocNG.Datum.wt d0 d.1) * ∑' t : R.RT d.1, (if ¬ LocNG.BBne (H := H) t.1 ∧ H.Zhat t.1.f t.1.f' ∈ c1 then ENNReal.ofReal (LocNG.mu P t.1) else 0)) = ENNReal.ofReal w * ∑' d : R.RD, ENNReal.ofReal (LocNG.Datum.wt d0 d.1) * (({Λ | LocNG.IsTermOver P d.1 (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧ ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)} : Set (Submodule M.L.O V)).encard : ℝ≥0∞) := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hk hrank hrel R d0 f f' hf hf' Y0 c1 hc1 hZ hex
  letI := hM.loc
  letI := hM.char0
  obtain ⟨d₁, t₁, ht₁, hZ₁⟩ := hex
  obtain ⟨S, ⟨c⟩⟩ := GlobalTheory.HL.CoordExist.exists_coord M hM H r k P hrank hrel
  obtain ⟨hT1, hT2, -⟩ := GlobalTheory.HL.CoordTermWt.terms_correspond M hM H r k P S c
  obtain ⟨hth, hN, hN', hSt, -⟩ := GlobalTheory.HL.CoordUnip.transport M hM H r k P S c
  obtain ⟨-, -, hbij, -⟩ := GlobalTheory.HL.CoordMass.transport M hM H r k P S c
  have aS := GlobalTheory.FrameAct.stabiliser_acts_on_terms M.L r k S
  have cls := GlobalTheory.HL.FrameClass.frame_classes M.L r k S
  have trm := GlobalTheory.HL.TermBasic.term_basic M.L r k S
  have vol := (GlobalTheory.HL.volSt M.L r k S).2
  obtain ⟨s₀, hs₀, A, A', hAA, ef, ef'⟩ :=
    frames_in_class M hM H r k P hrank hrel d₁ t₁ ht₁ f f' hf hf' Y0 c1 hc1 hZ₁ hZ
  obtain ⟨n, hn, rfl⟩ := hf
  obtain ⟨n', hn', rfl⟩ := hf'
  have h₁ := (hT1 d₁ t₁ ht₁).1
  have hs₀' : c.grp s₀ ∈ S.St := (hSt s₀).1 hs₀
  have hΛ₁t : S.IsTerm (c.dat d₁) (c.grp s₀ • c.lat t₁.abelian₂) := (aS _ _ h₁ _ hs₀').1
  set C₂ := S.Fr (c.dat d₁) (c.grp s₀ • c.lat t₁.abelian₂) with hC₂
  have hC₂' : C₂ = S.frameCls (fun b => c.e (n (P.A.f b))) (fun b => c.e (n' (P.B.f b))) := by
    rw [hC₂, (aS _ _ h₁ _ hs₀').2.2.2.2.1, GlobalTheory.HL.AbsGenMass.fr_eq hM c d₁ t₁ ht₁, (cls _ _).2.2]
    obtain ⟨a1, a2, a3, a4, C, hC, e1⟩ := hAA
    refine ((cls (fun b => c.grp s₀ (c.e (t₁.f b))) (fun b => c.grp s₀ (c.e (t₁.f' b)))).2.1
      (fun b => c.e (n (P.A.f b)), fun b => c.e (n' (P.B.f b))) ⟨A, A', a3, a4, fun i j h => ⟨a1.1 i j h, a2.1 i j h⟩,
      fun i => ⟨a1.2 i, a2.2 i⟩, fun i j => ⟨C i j, hC i j, ?_⟩, fun j => ?_, fun j => ?_⟩).1.symm
    · rw [e1, ← hth]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · have := congrFun ef j
      simp only [PairingClass.act] at this
      simp [this, CoordUnip.grp_apply]
    · have := congrFun ef' j
      simp only [PairingClass.act] at this
      simp [this, CoordUnip.grp_apply]
  have hI : S.IsIntCls C₂ := (trm _ _ hΛ₁t).2.2.2.2.2.2.1
  obtain ⟨-, -, hw1, hwinv⟩ := vol C₂ hI.1
  refine ⟨S.wC C₂, by linarith, ?_, ?_⟩
  · have hsum := GlobalTheory.HL.TotalWeight.sumCls_one_le M.L r k S ⟨_, _, hΛ₁t⟩
    have hle : ENNReal.ofReal (S.wC C₂) ≤ S.sumCls fun _ => 1 := by
      unfold Frames.sumCls
      refine le_trans ?_ (ENNReal.le_tsum (Quotient.mk (MulAction.orbitRel S.St (Set S.FrP)) C₂))
      have hrl : (MulAction.orbitRel S.St (Set S.FrP))
          (Quotient.mk (MulAction.orbitRel S.St (Set S.FrP)) C₂).out C₂ := Quotient.mk_out C₂
      obtain ⟨⟨h, hh⟩, e⟩ := MulAction.orbitRel_apply.1 hrl
      have e' : (Quotient.mk (MulAction.orbitRel S.St (Set S.FrP)) C₂).out = h • C₂ := e.symm
      have hint : S.IsIntCls (h • C₂) := by
        rw [hC₂, ← (aS _ _ hΛ₁t h hh).2.2.2.2.1]
        exact (trm _ _ (aS _ _ hΛ₁t h hh).1).2.2.2.2.2.2.1
      rw [e', if_pos hint, hwinv h hh, mul_one]
    rw [(GlobalTheory.HL.CoordHeight.height_eq M hM H r k P S c).1]
    have := hle.trans hsum
    exact (ENNReal.ofReal_le_ofReal_iff (by unfold Frames.Hp; positivity)).1 this
  · have conv : ∀ (s : Set (Term V M r)) (p : Term V M r → Prop) [∀ t, Decidable (p t)] (g : Term V M r → ℝ≥0∞),
        (∑' t : s, if p t.1 then g t.1 else 0) = ∑' t : {t // t ∈ s ∧ p t}, g t.1 := by
      intro s p _ g
      rw [tsum_subtype s (fun t => if p t then g t else 0)]
      rw [show (∑' t : {t // t ∈ s ∧ p t}, g t.1) = ∑' t : ({t | t ∈ s ∧ p t} : Set _), g t.1 from rfl,
        tsum_subtype]
      refine tsum_congr fun t => ?_
      by_cases h1 : t ∈ s <;> by_cases h2 : p t <;> simp [Set.indicator, h1, h2]
    have orb : ∀ X : Set S.FrP, (∃ s ∈ S.St, X = s • S.Fr (c.dat d₁) (c.lat t₁.abelian₂)) ↔
        ∃ s ∈ S.St, X = s • C₂ := by
      intro X
      rw [hC₂, (aS _ _ h₁ _ hs₀').2.2.2.2.1]
      constructor
      · rintro ⟨s, hs, e⟩
        refine ⟨s * (c.grp s₀)⁻¹, S.St.mul_mem hs (S.St.inv_mem hs₀'), ?_⟩
        rw [e, mul_smul, inv_smul_smul]
      · rintro ⟨s, hs, e⟩
        refine ⟨s * c.grp s₀, S.St.mul_mem hs hs₀', ?_⟩
        rw [e, mul_smul]
    have hC₁ := GlobalTheory.HL.AbsGenMass.fr_eq hM c d₁ t₁ ht₁
    have hclass : ∀ d t, LocNG.IsTermOver P d t →
        (H.Zhat t.f t.f' ∈ c1 ↔ ∃ s ∈ S.St, S.Fr (c.dat d) (c.lat t.abelian₂) = s • C₂) := by
      intro d t ht
      rw [GlobalTheory.HL.PairingClass.mem_class_iff M hM H r k P hrank hrel d₁ d t₁ t ht₁ ht Y0 c1 hc1 hZ₁,
        ← orb, GlobalTheory.HL.AbsGenMass.fr_eq hM c d t ht, hC₁]
      constructor
      · rintro ⟨s, hs, A, A', a1, a2, a3, a4, a5⟩
        refine ⟨c.grp s, (hSt s).1 hs, ?_⟩
        rw [(cls _ _).2.2]
        refine ((cls _ _).2.1 (fun b => c.e (t.f b), fun b => c.e (t.f' b))
          ⟨A, A', fun i j => (a1 i j).1, fun i j => (a1 i j).2.1, a2, a3,
            fun i j => hth ▸ (a1 i j).2.2, fun j => ?_, fun j => ?_⟩).1
        · simp [a4, Coord.grp]
        · simp [a5, Coord.grp]
      · rintro ⟨s, hs, e⟩
        have hm := (cls (fun b => c.e (t.f b)) (fun b => c.e (t.f' b))).1
        rw [e, (cls _ _).2.2] at hm
        obtain ⟨A, A', a1, a1', a2, a3, a6, a4, a5⟩ := hm
        refine ⟨c.grp.symm s, (hSt _).2 (by simpa using hs), A, A',
          fun i j => ⟨a1 i j, a1' i j, hth ▸ a6 i j⟩, a2, a3, fun j => c.e.injective ?_,
          fun j => c.e.injective ?_⟩
        · refine (a4 j).trans ?_
          simp [Coord.grp]
        · refine (a5 j).trans ?_
          simp [Coord.grp]
    have hstab : ∀ δ : S.Datum, ∀ s ∈ S.St, ∀ Λ, S.IsTerm δ Λ →
        (S.BBzero δ Λ ∧ ∃ s ∈ S.St, S.Fr δ Λ = s • C₂) →
        (S.BBzero δ (s • Λ) ∧ ∃ s' ∈ S.St, S.Fr δ (s • Λ) = s' • C₂) := by
      rintro δ h hh Λ hΛ ⟨hb, s, hs, e⟩
      refine ⟨(aS δ Λ hΛ h hh).2.2.2.2.2.2.2.1.2 hb, h * s, S.St.mul_mem hh hs, ?_⟩
      rw [(aS δ Λ hΛ h hh).2.2.2.2.1, e, mul_smul]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun d => ?_
    rw [mul_left_comm]
    congr 1
    have e0 := conv (R.RT d.1) (fun t => ¬ LocNG.BBne (H := H) t ∧ H.Zhat t.f t.f' ∈ c1)
      (fun t => ENNReal.ofReal (LocNG.mu P t))
    beta_reduce at e0
    rw [e0, GlobalTheory.HL.AbsGenMass.sum_eq_mass hM c R d.1 _
      (fun Λ => S.BBzero (c.dat d.1) Λ ∧ ∃ s ∈ S.St, S.Fr (c.dat d.1) Λ = s • C₂) (hstab _) (fun t ht => by
        rw [(hT1 _ t ht).2.2, not_not, hclass _ t ht]),
      hC₂, GlobalTheory.HL.MassOrbit.mass_orbit_class M.L r k S _ _ hΛ₁t, ← hC₂]
    unfold Frames.nT
    congr 2
    refine Eq.trans ?_ (hbij.1.encard_image _)
    congr 1
    ext Λ'
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hT, hB, hF⟩
      obtain ⟨⟨Λ, g, g', T, T'⟩, ht, rfl⟩ := hT2 d.1 Λ' hT
      have ht' := ht
      obtain ⟨h1, h2, ⟨n₀, hn₀, hg, hΛ⟩, ⟨n₀', hn₀', hg', hΛ'⟩, -⟩ := ht'
      dsimp only at h1 h2 hg hΛ hg' hΛ'
      subst h1 h2 hg hg'
      have hW := (GlobalTheory.HL.CoordTerm.isTermW_iff M hM H r k P S c d.1 n₀ n₀' Λ).1 ⟨ht, hn₀, hn₀', hΛ, hΛ'⟩
      have hmem : ((fun b => c.grp n (S.f b)), (fun b => c.grp n' (S.f' b))) ∈
          S.frameCls (fun b => c.grp n₀ (S.f b)) (fun b => c.grp n₀' (S.f' b)) := by
        rw [← (GlobalTheory.HL.WitIndep.witness_independence M.L r k S _ _ _ _ hW).2.2.1, hF, hC₂']
        have e1 : (fun b => c.grp n (S.f b)) = fun b => c.e (n (P.A.f b)) :=
          funext fun b => by rw [c.f_eq, CoordUnip.grp_apply]
        have e2 : (fun b => c.grp n' (S.f' b)) = fun b => c.e (n' (P.B.f b)) :=
          funext fun b => by rw [c.f'_eq, CoordUnip.grp_apply]
        rw [e1, e2]
        exact (cls _ _).1
      obtain ⟨m₂, hm₂, m₂', hm₂', e2, e2', hW2⟩ :=
        relift M.L r k S _ _ _ _ _ _ hW ((hN n).1 hn) ((hN' n').1 hn') hmem
      obtain ⟨n₂, rfl⟩ := c.grp.surjective m₂
      obtain ⟨n₂', rfl⟩ := c.grp.surjective m₂'
      have key := (GlobalTheory.HL.CoordTerm.isTermW_iff M hM H r k P S c d.1 n₂ n₂' Λ).2 hW2
      have q1 : (fun b => n (P.A.f b)) = fun b => n₂ (P.A.f b) := funext fun b => c.e.injective (by
        rw [← CoordUnip.grp_apply c n, ← CoordUnip.grp_apply c n₂, ← c.f_eq, e2])
      have q2 : (fun b => n' (P.B.f b)) = fun b => n₂' (P.B.f b) := funext fun b => c.e.injective (by
        rw [← CoordUnip.grp_apply c n', ← CoordUnip.grp_apply c n₂', ← c.f'_eq, e2'])
      refine ⟨Λ, ⟨?_, fun hb => ?_⟩, rfl⟩
      · rw [q1, q2]
        exact key.1
      · rw [q1, q2] at hb
        exact (hT1 _ _ key.1).2.2.1 hb hB
    · rintro ⟨Λ, ⟨ht, hb⟩, rfl⟩
      refine ⟨(hT1 _ _ ht).1, ?_, ?_⟩
      · by_contra hB
        exact hb ((hT1 _ _ ht).2.2.2 hB)
      · exact (GlobalTheory.HL.AbsGenMass.fr_eq hM c d.1 _ ht).trans hC₂'.symm
end GlobalTheory.HL.LocGenMass
