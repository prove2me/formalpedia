-- Prove2me | solution 1 for Formalism.L2.SG.LocVolKap.smul_eq_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:00:51.309077+00:00
-- url     : https://prove2.me/submissions/275c69be-f469-4703-a558-56eeee358fc5

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.LocVolKap
theorem _root_.solution {n : ℕ} (c : v.adicCompletionIntegers F) (y : Fin n → Fv F v ⊗[F] E) :
    c • y = sc (E := E) v (c : Fv F v) • y := by
  funext i
  show (c : Fv F v) • y i = ((c : Fv F v) ⊗ₜ[F] (1 : E)) * y i
  rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
  rfl
end Formalism.L2.SG.LocVolKap
