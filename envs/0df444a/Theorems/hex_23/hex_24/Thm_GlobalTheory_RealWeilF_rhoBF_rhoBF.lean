-- Prove2me | Theorems.hex_23.hex_24.Thm_GlobalTheory_RealWeilF_rhoBF_rhoBF
-- name    : GlobalTheory.RealWeilF.rhoBF_rhoBF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:59:54.235152+00:00
-- url     : https://prove2.me/theorems/23244e42-d5c9-5150-89b8-7a24da932b17
-- title:
--   Real Weil F: rho BF rho BF
-- statement:
--   The Real Weil F construction uses the rho BF rho BF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTopologicalRingAE.lean#L128-L131

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix
open GlobalTheory GlobalTheory.RealWeilF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.RealWeil
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E)
  (ψ : AddChar (AF F) ℂ)
variable {σ JS JT xi0 ψ}

theorem GlobalTheory.RealWeilF.rhoBF_rhoBF (hψ : IsCharAF F ψ) (w w' : WOF F E nS nT) (f : BBF σ JS JT xi0 ψ) :
    rhoBF σ JS JT xi0 ψ hψ w (rhoBF σ JS JT xi0 ψ hψ w' f) =
      ψ (symplOHF σ JS JT xi0 w w') • rhoBF σ JS JT xi0 ψ hψ (w + w') f := by sorry
