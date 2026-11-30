-- Prove2me | solution 1 for GlobalTheory.T.exists_compact_set_unitary_hermitian_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:14.124186+00:00
-- url     : https://prove2.me/submissions/d5a39625-0752-4fd7-947d-c6431366dbe1

import Mathlib
import Definitions.hex_1f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetUnitaryHermitianReal
import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetUnitaryHermitianRealStatement
import Theorems.hex_6f.hex_73.Thm_GlobalTheory_AnisoCpt_exists_isCompact_entries_of_anisotropic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (K : Type) [NontriviallyNormedField K] [ProperSpace K] [Algebra F K] (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → (∀ u : Fin M → K ⊗[F] E, hR K σ J u u = 0 → u = 0) → ∃ C : Set (K ⊗[F] E), IsCompact C ∧ ∀ g : Matrix (Fin M) (Fin M) (K ⊗[F] E), Formalism.UG.cT (sigR K σ) g * JR K J * g = JR K J → ∀ i j, g i j ∈ C := by
  first | exact @GlobalTheory.AnisoCpt.exists_isCompact_entries_of_anisotropic | exact GlobalTheory.AnisoCpt.exists_isCompact_entries_of_anisotropic | (intros; apply GlobalTheory.AnisoCpt.exists_isCompact_entries_of_anisotropic <;> assumption)
end _root_.GlobalTheory.T
