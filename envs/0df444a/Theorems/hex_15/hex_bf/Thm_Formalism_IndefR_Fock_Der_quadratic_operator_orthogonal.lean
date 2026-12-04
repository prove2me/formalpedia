-- Prove2me | Theorems.hex_15.hex_bf.Thm_Formalism_IndefR_Fock_Der_quadratic_operator_orthogonal
-- name    : Formalism.IndefR.Fock.Der.quadratic_operator_orthogonal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:47.447697+00:00
-- url     : https://prove2.me/theorems/15bfea2b-a9d5-5e68-a55f-7519c0beb834
-- title:
--   Der: quadratic operator orthogonal
-- statement:
--   The Der construction uses the quadratic operator orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L285-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L285-L299

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
variable {Sm : Set (Mx D m n → ℂ)} {aP aM : FVar D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)}

theorem Formalism.IndefR.Fock.Der.quadratic_operator_orthogonal [DecidableEq (FVar D m n)] (h : IsCCR Sm aP aM) {ip : (Mx D m n → ℂ) → (Mx D m n → ℂ) → ℂ}
    (hs : IsSesq Sm ip) (adj1 : ∀ k F G, F ∈ Sm → G ∈ Sm → ip (aP k F) G = ip F (aM k G))
    (adj2 : ∀ k F G, F ∈ Sm → G ∈ Sm → ip F (aP k G) = ip (aM k F) G) (τ : D.what₂.Tau)
    (N : Fin m × Fin n → Fin m × Fin n → ℂ) {f g : Mx D m n → ℂ} (hf : f ∈ Sm) (hg : g ∈ Sm)
    (hvf : ∀ k : Fin m × Fin n, aM (τ, k.1, k.2) f = 0) (hvg : ∀ k : Fin m × Fin n, aM (τ, k.1, k.2) g = 0) :
    ip (q1Op aP τ N f) g = 0 ∧ ip f (q1Op aP τ N g) = 0 := by sorry
