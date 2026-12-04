-- Prove2me | solution 1 for GlobalTheory.HL.PairingClass.mem_class_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:07:53.370344+00:00
-- url     : https://prove2.me/submissions/a177be6f-7e57-4f89-ad4b-35acbb85a4cd

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToLePerp
import Definitions.hex_7d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCommonStabiliserEqPairingMatrixStabiliser
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_a5.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverRelationUniqueness
import Theorems.hex_ee.hex_15.Thm_GlobalTheory_HL_PairingClass_UT_mul
import Theorems.hex_c8.hex_de.Thm_GlobalTheory_HL_PairingClass_IntM_mul
import Theorems.hex_00.hex_79.Thm_GlobalTheory_HL_PairingClass_UT_inv
import Theorems.hex_2a.hex_d2.Thm_GlobalTheory_HL_PairingClass_Tied_mul
import Theorems.hex_2c.hex_ae.Thm_GlobalTheory_HL_PairingClass_Tied_inv
import Theorems.hex_30.hex_ea.Thm_GlobalTheory_HL_PairingClass_tied_iff_span
import Theorems.hex_94.hex_da.Thm_GlobalTheory_HL_PairingClass_tied_iff_mul
import Theorems.hex_88.hex_2a.Thm_GlobalTheory_HL_PairingClass_act_act
import Theorems.hex_e0.hex_48.Thm_GlobalTheory_HL_PairingClass_map_act
import Theorems.hex_4c.hex_1d.Thm_GlobalTheory_HL_PairingClass_cT_mul
import Theorems.hex_13.hex_6e.Thm_GlobalTheory_HL_PairingClass_cT_one
import Theorems.hex_59.hex_2a.Thm_GlobalTheory_HL_PairingClass_Zhat_act
import Theorems.hex_4d.hex_83.Thm_GlobalTheory_HL_PairingClass_unitary_of_mem
import Theorems.hex_2a.hex_fb.Thm_GlobalTheory_HL_PairingClass_pull
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HL_CoordExist_exists_coord
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_89.hex_cc.Thm_GlobalTheory_HL_FrameOnto_unipotent_onto
import Theorems.hex_ef.hex_19.Thm_GlobalTheory_HL_FrameStab_stab_eq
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
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.PairingClass
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
namespace GlobalTheory.HL.PairingClass
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → ∀ (d₁ d : LocNG.Datum P) (t₁ t : Term V M r), LocNG.IsTermOver P d₁ t₁ → LocNG.IsTermOver P d t → ∀ (Y0 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (c1 : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) E)), c1 = {Y | ∃ A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, ((∀ a b, b < a → A a b = 0) ∧ (∀ a, A a a = 1) ∧ ∀ a b, A a b ∈ M.L.O) ∧ ((∀ a b, b < a → A' a b = 0) ∧ (∀ a, A' a a = 1) ∧ ∀ a b, A' a b ∈ M.L.O) ∧ (∀ a b, A a b - A' a b ∈ Submodule.span M.L.O {algebraMap F E (LocNG.theta M)}) ∧ Y = (A.transpose.map M.L.cj) * Y0 * A'} → H.Zhat t₁.f t₁.f' ∈ c1 → (H.Zhat t.f t.f' ∈ c1 ↔ ∃ s ∈ P.St, ∃ A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, (∀ i j, A i j ∈ M.L.O ∧ A' i j ∈ M.L.O ∧ ∃ c ∈ M.L.O, A' i j - A i j = algebraMap F E (LocNG.theta M) * c) ∧ (∀ i j, j < i → A i j = 0 ∧ A' i j = 0) ∧ (∀ i, A i i = 1 ∧ A' i i = 1) ∧ (∀ j, t.f j = ∑ i, A i j • s (t₁.f i)) ∧ ∀ j, t.f' j = ∑ i, A' i j • s (t₁.f' i)) := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hrk hP d₁ d t₁ t ht₁ ht Y0 c1 hc1 hZ1
  have := hM.loc
  have := hM.char0
  obtain ⟨S, ⟨c⟩⟩ := CoordExist.exists_coord M hM H r k P hrk hP
  obtain ⟨-, hN, hN', hSt, -⟩ := CoordUnip.transport M hM H r k P S c
  obtain ⟨on, on', -⟩ := FrameOnto.unipotent_onto M.L r k S
  obtain ⟨-, stab⟩ := FrameStab.stab_eq M.L r k S
  have hmem : ∀ Y, Y ∈ c1 ↔ ∃ A A', Tied M.L.O (algebraMap F E (LocNG.theta M)) A A' ∧
      Y = cT M.L A * Y0 * A' := by
    intro Y
    rw [hc1]
    constructor
    · rintro ⟨A, A', h1, h2, h3, h4⟩
      exact ⟨A, A', (tied_iff_span _ _ _ _).1 ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨A, A', h, h4⟩
      obtain ⟨h1, h2, h3⟩ := (tied_iff_span _ _ _ _).2 h
      exact ⟨A, A', h1, h2, h3, h4⟩
  have hfr : ∀ {d : LocNG.Datum P} {t : Term V M r}, LocNG.IsTermOver P d t →
      ∃ u u' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, UT u ∧ UT u' ∧ t.f = act P.A.f u ∧ t.f' = act P.B.f u' := by
    rintro d t ⟨-, -, ⟨n, hn, e, -⟩, ⟨n', hn', e', -⟩, -⟩
    obtain ⟨u, hu, h⟩ := on _ ((hN n).1 hn)
    obtain ⟨u', hu', h'⟩ := on' _ ((hN' n').1 hn')
    exact ⟨u, u', hu, hu', e.trans (pull c n _ _ c.f_eq u h), e'.trans (pull c n' _ _ c.f'_eq u' h')⟩
  have hZ0 : S.Zh = H.Zhat P.A.f P.B.f := by
    ext a b
    simp only [Frames.Zh, HermSp.Zhat, Matrix.of_apply, c.f_eq, c.f'_eq, c.h_eq]
  obtain ⟨a₁, a₁', ha₁, e₁⟩ := (hmem _).1 hZ1
  rw [hmem]
  constructor
  · rintro ⟨a, a', ha, e⟩
    obtain ⟨b₁, b₁', hb₁, p1, -, p1', -⟩ := ha₁.inv
    have hA := hb₁.mul ha
    have eZ : H.Zhat t.f t.f' = cT M.L (b₁ * a) * H.Zhat t₁.f t₁.f' * (b₁' * a') := by
      have : cT M.L (b₁ * a) * H.Zhat t₁.f t₁.f' * (b₁' * a') =
          cT M.L (a₁ * b₁ * a) * Y0 * (a₁' * b₁' * a') := by
        simp only [e₁, cT_mul, mul_assoc]
      rw [this, p1, p1', one_mul, one_mul, e]
    generalize b₁ * a = A at hA eZ
    generalize b₁' * a' = A' at hA eZ
    obtain ⟨B, B', hB, q1, q2, q1', q2'⟩ := hA.inv
    obtain ⟨u₁, u₁', hu₁, hu₁', f₁, f₁'⟩ := hfr ht₁
    obtain ⟨u, u', hu, hu', f, f'⟩ := hfr ht
    obtain ⟨v, hv, w1, w2, -⟩ := hu₁.inv
    obtain ⟨v', hv', w1', w2', -⟩ := hu₁'.inv
    rw [f, f', f₁, f₁', Zhat_act, Zhat_act, ← hZ0] at eZ
    have key : cT M.L (u * B * v) * S.Zh * (u' * B' * v') = S.Zh := by
      have h1 : cT M.L (u * B * v) * S.Zh * (u' * B' * v') =
          cT M.L (B * v) * (cT M.L u * S.Zh * u') * (B' * v') := by
        simp only [cT_mul, mul_assoc]
      have h2 : cT M.L (B * v) * (cT M.L A * (cT M.L u₁ * S.Zh * u₁') * A') * (B' * v') =
          cT M.L (u₁ * (A * B) * v) * S.Zh * (u₁' * (A' * B') * v') := by
        simp only [cT_mul, mul_assoc]
      rw [h1, eZ, h2, q1, q1', mul_one, mul_one, w1, w1', cT_one, one_mul, mul_one]
    obtain ⟨h, hh, g1, g2⟩ := (stab _ _ ((hu.mul hB.1).mul hv) ((hu'.mul hB.2.1).mul hv')).1 key
    obtain ⟨s, rfl⟩ := c.grp.surjective h
    have k1 := pull c s _ _ c.f_eq _ g1
    have k2 := pull c s _ _ c.f'_eq _ g2
    obtain ⟨z1, z2, z3⟩ := (tied_iff_mul _ _ _ _).2 hA
    refine ⟨s, (hSt s).2 hh, A, A', z1, z2, z3, ?_, ?_⟩
    · refine congrFun (show t.f = act (fun i => s (t₁.f i)) A from ?_)
      rw [f, f₁, map_act, k1, act_act, act_act]
      congr 1
      have : u * B * v * (u₁ * A) = u * (B * (v * u₁) * A) := by simp only [mul_assoc]
      rw [this, w2, mul_one, q2, mul_one]
    · refine congrFun (show t.f' = act (fun i => s (t₁.f' i)) A' from ?_)
      rw [f', f₁', map_act, k2, act_act, act_act]
      congr 1
      have : u' * B' * v' * (u₁' * A') = u' * (B' * (v' * u₁') * A') := by simp only [mul_assoc]
      rw [this, w2', mul_one, q2', mul_one]
  · rintro ⟨s, hs, A, A', z1, z2, z3, g1, g2⟩
    have hA := (tied_iff_mul _ _ _ _).1 ⟨z1, z2, z3⟩
    have k1 : t.f = act (fun i => s (t₁.f i)) A := funext g1
    have k2 : t.f' = act (fun i => s (t₁.f' i)) A' := funext g2
    have hz : H.Zhat (fun i => s (t₁.f i)) (fun i => s (t₁.f' i)) = H.Zhat t₁.f t₁.f' := by
      ext a b
      exact unitary_of_mem hs.1 _ _
    refine ⟨a₁ * A, a₁' * A', ha₁.mul hA, ?_⟩
    rw [k1, k2, Zhat_act, hz, e₁]
    simp only [cT_mul, mul_assoc]
end GlobalTheory.HL.PairingClass
