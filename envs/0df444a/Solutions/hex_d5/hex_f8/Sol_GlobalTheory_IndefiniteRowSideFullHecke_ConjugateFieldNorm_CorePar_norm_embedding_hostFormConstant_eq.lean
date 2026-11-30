-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar.norm_embedding_hostFormConstant_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:58:55.431269+00:00
-- url     : https://prove2.me/submissions/ab0241db-6e63-4370-a6aa-319b442f87b4

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_19.hex_8a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegrableOnIntegrand
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ConjugateFieldNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F E]
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar
variable {F} {R : Nums E} (Q : CorePar F R)
namespace GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar
theorem _root_.solution (τ : E →+* ℂ) : ‖τ Q.xi0‖ = Q.xiAbs := by
  have h : τ (Q.H.rt : E) ^ 2 = -(Q.H.d : ℂ) := by
    have := congrArg (fun x : 𝓞 E => τ (x : E)) Q.H.rt_sq
    simpa using this
  have h2 : ‖τ (Q.H.rt : E)‖ = Real.sqrt Q.H.d := by
    rw [← Real.sqrt_sq (norm_nonneg (τ (Q.H.rt : E))), ← norm_pow, h]; simp
  simp [xi0, xiAbs, h2]
end GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar
