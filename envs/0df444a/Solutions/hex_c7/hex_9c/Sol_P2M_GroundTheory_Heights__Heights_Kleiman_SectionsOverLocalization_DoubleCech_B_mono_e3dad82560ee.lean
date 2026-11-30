-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_B_mono_e3dad82560ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:53.364159+00:00
-- url     : https://prove2.me/submissions/0ef94064-b900-479c-88fb-0f19c1dcf99f

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
import Theorems.hex_2d.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_of_subset_f52175062246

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
omit [Fintype K] [LinearOrder K] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace DoubleCech
theorem _root_.solution {B : (∀ k, Finset (ι k)) → Submodule F Ω}
    (hMI : ∀ J (I I' : ∀ k, Finset (ι k)), (∀ k, I k ⊆ I' k) → CellMeets y I' → M J I ≤ M J I')
    (hcol : ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → CellMeets y I → CechAugExact F (fun J => M J I) (B I))
    (J₀ : Kleiman.Cech.Idx (Kleiman.support x) 0) :
    ∀ I I' : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → (∀ k, (I' k).Nonempty) → (∀ k, I k ⊆ I' k) →
      CellMeets y I' → B I ≤ B I' := by
  intro I I' hne hne' hsub hm' m hm
  have hmI : CellMeets y I := cellMeets_of_subset hsub hm'
  have hall : ∀ J, m ∈ M J I' := fun J => hMI J I I' hsub hm' ((hcol I hne hmI).1 J hm)
  obtain ⟨b, hb, hbJ⟩ := (hcol I' hne' hm').2.1 (fun _ => m)
    (by rw [Kleiman.Cech.Cdeg, Submodule.mem_pi]; exact fun J _ => hall J.1)
    (Kleiman.Cech.d_zero_of_compat (fun _ => m) (fun _ _ _ => rfl))
  rw [hbJ J₀]
  exact hb
end DoubleCech
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
