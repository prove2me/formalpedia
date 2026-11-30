-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.tup_cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:34.909055+00:00
-- url     : https://prove2.me/submissions/85fde8e3-412b-4f6c-a0bb-36f21ff444e5

import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Definitions.hex_db.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_HfinExistsMat
import Theorems.hex_7a.hex_31.Thm_Formalism_IndefR_Eqv_G5_tns_cocompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution (M n : ℕ) : ∃ K : Set (Fin n → Fin M → AF F ⊗[F] E), IsCompact K ∧
    ∀ Y, ∃ X : Fin n → Fin M → E, Y - ratTup (F := F) (AF F) X ∈ K := by
  obtain ⟨K, hK, hKy⟩ := tns_cocompact (F := F) (E := E)
  refine ⟨Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => K,
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hK, fun Y => ?_⟩
  choose X hX using fun a i => hKy (Y a i)
  exact ⟨X, fun a _ i _ => hX a i⟩
end Formalism.IndefR.Eqv.G5
