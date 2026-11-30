-- Prove2me | solution 1 for GlobalTheory.T.exists_smul_localWitt_free_tuple_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:16:42.100309+00:00
-- url     : https://prove2.me/submissions/bdee7272-03aa-46fc-84cd-d05d4776b3cb

import Mathlib
import Definitions.hex_1b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulLocalWittFreeTupleGram
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_fb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulLocalWittFreeTupleGramStatement
import Theorems.hex_64.hex_4b.Thm_GlobalTheory_LocalWittFree_exists_smul_ratTup_eq
import Theorems.hex_68.hex_1a.Thm_GlobalTheory_LocalWittND_exists_smul_ratTup_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → ∀ y : Fin (r + 1) → Fin n → Fv F v ⊗[F] E, LinearIndependent (Fv F v ⊗[F] E) y → gramR (Fv F v) σ J y = (gramE σ J (F0 P)).map (inclR (Fv F v)) → ∃ g : HA (Fv F v) σ J, g • ratTup (Fv F v) (F0 P) = y := by
  first | exact @GlobalTheory.LocalWittFree.exists_smul_ratTup_eq | exact GlobalTheory.LocalWittFree.exists_smul_ratTup_eq | (intros; apply GlobalTheory.LocalWittFree.exists_smul_ratTup_eq <;> assumption)
end _root_.GlobalTheory.T
