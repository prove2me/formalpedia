-- Prove2me | solution 1 for GlobalTheory.StdPar.UnipCrit.mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:49:44.049827+00:00
-- url     : https://prove2.me/submissions/e404a59c-065e-4d49-8b66-ac97111825c2

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicColumnStable
import Theorems.hex_fb.hex_70.Thm_GlobalTheory_StdPar_UnipCrit_colSpan_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.UnipCrit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {r : ℕ}
omit [NumberField E]
namespace GlobalTheory.StdPar.UnipCrit
theorem _root_.solution (X : Matrix (Fin n) (Fin r) E) (M : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) (i : Fin r)
    (hM : ∀ j : Fin r, M *ᵥ (adMat F X)ᵀ j - (adMat F X)ᵀ j ∈ GlobalTheory.StdPar.colSpan F X {l | l < j ∧ l ≤ i})
    (I : Set (Fin r)) (hI : ∀ l ∈ I, ∀ m < l, m ∈ I) :
    ∀ y ∈ GlobalTheory.StdPar.colSpan F X I, M *ᵥ y ∈ GlobalTheory.StdPar.colSpan F X I := by
  have : GlobalTheory.StdPar.colSpan F X I ≤ (GlobalTheory.StdPar.colSpan F X I).comap M.mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    have h1 : (adMat F X)ᵀ l ∈ GlobalTheory.StdPar.colSpan F X I := Submodule.subset_span ⟨l, hl, rfl⟩
    have h2 := colSpan_mono (F := F) X (I' := I) (fun m hm => hI l hl m hm.1) (hM l)
    have h3 := add_mem h2 h1
    rw [sub_add_cancel] at h3
    exact h3
  exact fun y hy => this hy
end GlobalTheory.StdPar.UnipCrit
