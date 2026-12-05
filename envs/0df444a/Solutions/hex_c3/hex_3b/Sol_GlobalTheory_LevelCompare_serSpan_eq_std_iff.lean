-- Prove2me | solution 1 for GlobalTheory.LevelCompare.serSpan_eq_std_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:24.75223+00:00
-- url     : https://prove2.me/submissions/43ad5047-67fb-4e38-a491-5e179c8d5dc2

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_fa.hex_1e.Thm_GlobalTheory_LevelCompare_serMul_low
import Theorems.hex_c2.hex_7c.Thm_GlobalTheory_LevelCompare_serMul_mem_shiftSer
import Theorems.hex_30.hex_fb.Thm_GlobalTheory_LevelCompare_serSpan_eq_graded
import Theorems.hex_59.hex_17.Thm_GlobalTheory_LevelCompare_serSpan_le
import Theorems.hex_c0.hex_5a.Thm_GlobalTheory_LevelCompare_single_mem_shiftSer
import Theorems.hex_55.hex_f9.Thm_GlobalTheory_LevelCompare_subset_serSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {L M M' M'' : Type} [Field L] [AddCommGroup M] [Module L M] [AddCommGroup M'] [Module L M']
  [AddCommGroup M''] [Module L M'']
theorem solution (D : Submodule L M) [FiniteDimensional L D] (S : Set (ℤ → M))
    (hS : ∀ y ∈ S, IsLaurent y) :
    serSpan L S = shiftSer 0 D ↔ (∀ y ∈ S, y ∈ shiftSer 0 D) ∧ Submodule.span L ((fun y => y 0) '' S) = D := by
  constructor
  · intro h
    have h1 : ∀ y ∈ S, y ∈ shiftSer 0 D := fun y hy => h ▸ subset_serSpan hy (hS y hy)
    refine ⟨h1, le_antisymm (Submodule.span_le.2 ?_) fun d hd => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (h1 y hy).2 0
    · have h2 : serSpan L S ≤ (Submodule.span L ((fun y => y 0) '' S)).comap (LinearMap.proj (0 : ℤ)) :=
        serSpan_le fun f y hy _ => by
          change serMul f y 0 ∈ Submodule.span L ((fun y => y 0) '' S)
          rw [serMul_low f (m := 0) (h1 y hy).1]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hy, rfl⟩)
      simpa using h2 (h.ge (single_mem_shiftSer 0 hd))
  · rintro ⟨h1, h2⟩
    have hle : serSpan L S ≤ shiftSer 0 D := serSpan_le fun f y hy _ => serMul_mem_shiftSer f (h1 y hy)
    let A : ℤ → Submodule L M := fun a => if a ≤ 0 then D else ⊥
    have hAD : ∀ a, A a ≤ D := fun a => by
      simp only [A]; split_ifs
      · exact le_rfl
      · exact bot_le
    have e : serSpan L S = gradedSer A := by
      refine serSpan_eq_graded A (fun a b hab => ?_) (Submodule.finiteDimensional_of_le (iSup_le hAD))
        (fun x hx => by simpa [A] using hx 1) S (fun y hy k => ?_) fun k w hw => ?_
      · by_cases hb : b ≤ 0
        · simp [A, hb, hab.trans hb]
        · simp [A, hb]
      · by_cases hk : -k ≤ 0
        · simpa only [A, if_pos hk] using (h1 y hy).2 k
        · rw [(h1 y hy).1 k (by omega)]; exact zero_mem _
      · rcases lt_trichotomy k 0 with hk | rfl | hk
        · have : w = 0 := by simpa only [A, if_neg (show ¬ -k ≤ 0 by omega), Submodule.mem_bot] using hw
          exact ⟨0, zero_mem _, fun _ _ => zero_mem _, by simp [this]⟩
        · have h3 : D ≤ (serSpan L S).map (LinearMap.proj (0 : ℤ)) := by
            rw [← h2, Submodule.span_le]
            rintro _ ⟨y, hy, rfl⟩
            exact ⟨y, subset_serSpan hy (hS y hy), rfl⟩
          obtain ⟨y, hy, rfl⟩ := h3 (hAD _ hw)
          exact ⟨y, hy, fun j hj => by rw [(hle hy).1 j (by omega)]; exact zero_mem _, by simp⟩
        · refine ⟨0, zero_mem _, fun _ _ => zero_mem _, ?_⟩
          simpa only [A, if_pos (show -k + 1 ≤ 0 by omega), Pi.zero_apply, zero_sub, neg_mem_iff] using hAD _ hw
    refine le_antisymm hle (le_trans ?_ e.ge)
    exact le_iSup_of_le (f := fun a => shiftSer a (A a)) 0 (by simp [A])
