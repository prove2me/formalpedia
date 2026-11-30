-- Prove2me | solution 1 for GlobalTheory.T.finiteAdelicUnitaryGroup_stabilizers_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:42.315856+00:00
-- url     : https://prove2.me/submissions/44f51b5a-32ee-4638-bcaf-26e1bfbef375

import Mathlib
import Definitions.hex_a2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdelicUnitaryGroupStabilizersUnimodular
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_5a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdelicUnitaryGroupStabilizersUnimodularStatement
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_FiniteAdelicUnimod_unimodularOver_finiteAdele


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → UnimodularOver (Af F) σ J := by
  first | exact @GlobalTheory.FiniteAdelicUnimod.unimodularOver_finiteAdele | exact GlobalTheory.FiniteAdelicUnimod.unimodularOver_finiteAdele | (intros; apply GlobalTheory.FiniteAdelicUnimod.unimodularOver_finiteAdele <;> assumption)
end _root_.GlobalTheory.T
