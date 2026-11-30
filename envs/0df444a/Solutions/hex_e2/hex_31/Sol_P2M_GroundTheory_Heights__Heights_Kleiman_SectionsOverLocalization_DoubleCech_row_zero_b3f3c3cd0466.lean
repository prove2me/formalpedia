-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_row_zero_b3f3c3cd0466
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:55.059475+00:00
-- url     : https://prove2.me/submissions/52089dea-e8ab-4bb8-8426-04d4f6af298f

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
import Theorems.hex_ff.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellD_const_1924400856c9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω} {y : (Σ k, ι k) → Ω}
  {M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace DoubleCech
theorem _root_.solution (hMI : ∀ J (I I' : ∀ k, Finset (ι k)), (∀ k, I k ⊆ I' k) → CellMeets y I' → M J I ≤ M J I')
    (hM : ∀ J I, ¬ CellMeets y I → M J I = ⊥)
    (T : Kleiman.SubSystem F x Ω) (hrow : ∀ J, CellAugExact F y (M J) ((T.sub J).restrictScalars F)) (p : ℕ) :
    LinearMap.ker (DoubleCech.hD y M hMI 0 p) = LinearMap.range (DoubleCech.aug y T M hrow p) := by
  classical
  refine le_antisymm (fun s hs => ?_) ?_
  · have hs' : ∀ J, cellD F y 0 (s.1 J) = 0 := fun J => congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hs)) J
    have hmem : ∀ J, s.1 J ∈ cellCOf F (M J.1) 0 := DoubleCech.mem_dsub'.1 s.2
    choose a ha hac using fun J => (hrow J.1).2.1 (s.1 J) (hmem J) (hs' J)
    refine ⟨fun J => ⟨a J, ha J⟩, Subtype.ext (funext fun J => funext fun c => ?_)⟩
    change (if CellMeets y c.1 then a J else 0) = s.1 J c
    split_ifs with h
    · exact (hac J c h).symm
    · have h0 := mem_cellCOf.1 (hmem J) c
      rw [hM J.1 c.1 h, Submodule.mem_bot] at h0
      exact h0.symm
  · rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    exact Subtype.ext (funext fun J => cellD_const _ (t J : Ω) fun c hc => if_pos hc)
end DoubleCech
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
