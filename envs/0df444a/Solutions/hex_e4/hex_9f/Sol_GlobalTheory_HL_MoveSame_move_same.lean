-- Prove2me | solution 1 for GlobalTheory.HL.MoveSame.move_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:43.835698+00:00
-- url     : https://prove2.me/submissions/23c3e864-8e72-485f-b906-54c9fcca410b

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_9c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnesses
import Definitions.hex_3c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetFramesDatumMovePropertiesStatement
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MoveLatticeIsTermSameDatumWithWitnessesStatement
import Definitions.hex_ea.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianMovePreservesFrameLatticeLevels
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_HL_MoveSame_transfer
import Theorems.hex_b8.hex_f8.Thm_GlobalTheory_HL_MoveSame_mem_Mof
import Theorems.hex_c7.hex_2d.Thm_GlobalTheory_HL_MoveSame_exists_coef_map
import Theorems.hex_21.hex_8f.Thm_GlobalTheory_HL_MoveSame_iso_span
import Theorems.hex_b6.hex_07.Thm_GlobalTheory_HL_MoveSame_indep
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8b.hex_90.Thm_GlobalTheory_HL_EichlerUnip_spanTo_mono
import Theorems.hex_6d.hex_86.Thm_GlobalTheory_HL_Eichler_hf_cj
import Theorems.hex_52.hex_49.Thm_GlobalTheory_HL_Eichler_hf_neg_r
import Theorems.hex_72.hex_87.Thm_GlobalTheory_HL_Eichler_hf_smul_r
import Theorems.hex_6e.hex_f3.Thm_GlobalTheory_HL_FrameOnto_spanTo_mono
import Theorems.hex_d9.hex_96.Thm_GlobalTheory_HL_MoveFacts_spanTo_mono
import Theorems.hex_e1.hex_15.Thm_GlobalTheory_HL_TermBasic_map_mem
import Theorems.hex_22.hex_62.Thm_GlobalTheory_HL_TermBasic_self_mem
import Theorems.hex_a0.hex_e0.Thm_GlobalTheory_HL_TermBasic_spanTo_mono
import Theorems.hex_4c.hex_98.Thm_GlobalTheory_HL_TermBasic_sub_mem
import Theorems.hex_75.hex_76.Thm_GlobalTheory_HL_TermBasic_term_basic
import Theorems.hex_a6.hex_15.Thm_GlobalTheory_HL_WitIndep_th_mul
import Theorems.hex_64.hex_9b.Thm_GlobalTheory_HL_WitIndep_witness_independence
import Theorems.hex_01.hex_eb.Thm_GlobalTheory_T_hermitianDoubleCosetFrames_datum_move_properties
import Theorems.hex_09.hex_0c.Thm_GlobalTheory_T_move_lattice_isTerm_same_datum_with_witnesses
import Theorems.hex_0f.hex_7d.Thm_GlobalTheory_UnramOrder_cj_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.MoveSame
open GlobalTheory.HL.Eichler
namespace GlobalTheory.HL.MoveSame
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ (r k : ℕ) (S : Frames L r k), ∀ (j : Fin r) (β βJ : ℕ) (d : S.Datum) (Λ : Submodule L.O S.V), S.IsTerm d Λ → S.InFF β (j + 1) βJ d Λ → ∀ x x' u s, S.IsMove (j + 1) d Λ x x' u s → ∀ Λ₁ : Submodule L.O S.V, (Λ₁ : Set S.V) = S.moved Λ x u s → S.IsTerm d Λ₁ ∧ ∀ y ∈ (S.spanTo S.f (j + 1) ⊔ S.spanTo S.f' (j + 1)), (y ∈ Λ → y ∈ Λ₁) ∧ (y ∈ S.M d Λ₁ ↔ y ∈ S.M d Λ) ∧ S.lev (S.fr d Λ₁) (S.fr' d Λ₁) y = S.lev (S.fr d Λ) (S.fr' d Λ) y := by
  intro F _ _ _ _ _ E _ _ _ L r k S j β βJ d Λ hT hF x x' u s hM Λ₁ hΛ₁
  obtain ⟨n₀, hn₀, n₀', hn₀', n'', hn'', -, e0i, e0', e'', emv, hW₁⟩ :=
    GlobalTheory.T.move_lattice_isTerm_same_datum_with_witnesses L r k S j β βJ d Λ hT hF x x' u s hM
  obtain ⟨hsx, -, -, -, -, -, -, -, -, hxX, hxX'⟩ :=
    GlobalTheory.T.hermitianDoubleCosetFrames_datum_move_properties L r k S j β βJ d Λ hT hF x x' u s hM
  have eΛ : n₀⁻¹ • Λ = Λ₁ := SetLike.coe_injective (emv.trans hΛ₁.symm)
  rw [eΛ] at hW₁
  obtain ⟨-, hW, -, -, -, hli, -⟩ := TermBasic.term_basic L r k S d Λ hT
  obtain ⟨-, eM, -, eL, -⟩ := WitIndep.witness_independence L r k S d Λ₁ _ _ hW₁
  have hli₁ := indep S hW₁.2.2.1 hW₁.2.2.2.1
  have hg : ∀ a (j : Fin r), hf L S.Hm (S.f a) (S.f j.castSucc) = 0 := fun a j => by
    simp [S.gram, Fin.castSucc_ne_last]
  have hg' : ∀ a (j : Fin r), hf L S.Hm (S.f' a) (S.f' j.castSucc) = 0 := fun a j => by
    simp [S.gram', Fin.castSucc_ne_last]
  obtain ⟨-, -, hb, -, huΛ, hu, -, -⟩ := hM
  have hH := S.herm.1
  have hyu : ∀ y ∈ S.spanTo S.f (j + 1) ⊔ S.spanTo S.f' (j + 1), hf L S.Hm y u = 0 := fun y hy => by
    rw [← hf_cj L hH, hu y hy, map_zero]
  have hJ : (j : ℕ) + 1 ≤ r := j.2
  have hn := hW.2.2.1
  have hn' := hW.2.2.2.1
  have f1 : ∀ i : Fin (r + 1), (i : ℕ) < j + 1 → (n₀⁻¹ * (S.wit d Λ).1) (S.f i) = S.fr d Λ i := by
    intro i hi
    have hm : S.fr d Λ i ∈ S.spanTo S.f (j + 1) :=
      TermBasic.map_mem hg hn _ (TermBasic.self_mem S S.f hi)
    show n₀⁻¹ (S.fr d Λ i) = _
    rw [e0i, eich, hf_neg_r, hyu _ (Submodule.mem_sup_left hm), iso_span S hg hm x hxX]
    simp
  have f2 : ∀ i : Fin (r + 1), (i : ℕ) < j + 1 →
      (n'' * n₀' * (S.wit d Λ).2) (S.f' i) = S.fr' d Λ i := by
    intro i hi
    have hm : S.fr' d Λ i ∈ S.spanTo S.f' (j + 1) :=
      TermBasic.map_mem hg' hn' _ (TermBasic.self_mem S S.f' hi)
    show n'' (n₀' (S.fr' d Λ i)) = _
    rw [e0', eich, hyu _ (Submodule.mem_sup_right hm), iso_span S hg' hm x' hxX']
    simp only [zero_smul, add_zero, sub_zero]
    exact e'' _ (iso_span S hg' hm)
  refine ⟨⟨(_, _), hW₁⟩, fun y hy => ?_⟩
  have hyu0 := hyu y hy
  obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c, hc, ec⟩ := exists_coef_map S hg hn hv
  obtain ⟨c', hc', ec'⟩ := exists_coef_map S hg' hn' hv'
  have e1 : v + v' = ∑ i, c i • S.fr d Λ i + ∑ i, c' i • S.fr' d Λ i := by
    rw [ec, ec']; rfl
  have e2 : v + v' = ∑ i, c i • (n₀⁻¹ * (S.wit d Λ).1) (S.f i) +
      ∑ i, c' i • (n'' * n₀' * (S.wit d Λ).2) (S.f' i) := by
    rw [e1]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · by_cases hi : (i : ℕ) < j + 1
      · rw [f1 i hi]
      · rw [hc i hi, zero_smul, zero_smul]
    · by_cases hi : (i : ℕ) < j + 1
      · rw [f2 i hi]
      · rw [hc' i hi, zero_smul, zero_smul]
  refine ⟨fun hyΛ => ?_, ?_, ?_⟩
  · have hvX : v ∈ S.X := TermBasic.spanTo_mono S S.f hJ hv
    have hvX' : v' ∈ S.X' := TermBasic.spanTo_mono S S.f' hJ hv'
    obtain ⟨a, ha, ea⟩ := hF.1.2.2 x hxX x' hxX' _ (S.X.smul_mem (algebraMap F E S.th) hvX) _
      (S.X'.smul_mem (algebraMap F E S.th) hvX') hb ⟨_, hyΛ, (smul_add _ _ _).symm⟩
    rw [Frames.h, hf_smul_r, AlgEquiv.commutes] at ea
    have ea2 : hf L S.Hm x v' = a := by
      have := congrArg (algebraMap F E S.th⁻¹ * ·) ea
      simpa only [← mul_assoc, WitIndep.th_mul S, one_mul] using this
    have ea3 : hf L S.Hm (v + v') x = L.cj a := by
      rw [hf_add_l, iso_span S hg hv x hxX, zero_add, ← ea2, hf_cj L hH]
    rw [← SetLike.mem_coe, hΛ₁]
    show eich L S.Hm x u s (v + v') ∈ Λ
    rw [eich, hyu0, ea3, zero_smul, add_zero]
    exact Λ.sub_mem hyΛ (Λ.smul_mem (⟨_, UnramOrder.cj_mem L ha⟩ : L.O) (Λ.add_mem huΛ hsx))
  · rw [eM, Frames.M, mem_Mof, mem_Mof]
    exact ⟨transfer hli₁ e2 e1 _, transfer hli e1 e2 _⟩
  · rw [eL, Frames.lev, Frames.lev]
    congr 1
    ext t
    exact ⟨transfer hli₁ e2 e1 _, transfer hli e1 e2 _⟩
end GlobalTheory.HL.MoveSame
