-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_row_succ_d11e887ddc36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:40:39.276764+00:00
-- url     : https://prove2.me/submissions/cb0eb382-72cf-428b-b4da-ed5106fc22fd

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset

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
theorem _root_.solution [∀ k, Fintype (ι k)] (hSq : CellDSq.Statement)
    (hMI : ∀ J (I I' : ∀ k, Finset (ι k)), (∀ k, I k ⊆ I' k) → CellMeets y I' → M J I ≤ M J I')
    (T : Kleiman.SubSystem F x Ω) (hrow : ∀ J, CellAugExact F y (M J) ((T.sub J).restrictScalars F)) (p q : ℕ) :
    LinearMap.ker (DoubleCech.hD y M hMI (q + 1) p) = LinearMap.range (DoubleCech.hD y M hMI q p) := by
  refine le_antisymm (fun s hs => ?_) ?_
  · have hs' : ∀ J, cellD F y (q + 1) (s.1 J) = 0 := fun J =>
      congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hs)) J
    have hmem : ∀ J, s.1 J ∈ cellCOf F (M J.1) (q + 1) := DoubleCech.mem_dsub'.1 s.2
    choose t ht htd using fun J => (hrow J.1).2.2 q (s.1 J) (hmem J) (hs' J)
    exact ⟨⟨t, DoubleCech.mem_dsub'.2 ht⟩, Subtype.ext (funext fun J => htd J)⟩
  · rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    exact Subtype.ext (funext fun J => hSq F K ι Ω y q (t.1 J))
end DoubleCech
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
