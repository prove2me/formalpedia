-- Prove2me | Theorems.hex_46.hex_c8.Thm_GlobalTheory_Growth_exists_gens
-- name    : GlobalTheory.Growth.exists_gens
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:54:22.305224+00:00
-- url     : https://prove2.me/theorems/46c85bc5-e7d1-5a21-8e66-fe3854bed32b
-- title:
--   Growth: exists gens
-- statement:
--   The Growth construction uses the exists gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L96-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L96-L149

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw}
variable {r : ℕ} {ρ : GE N →* GL (Fin r) (X.O0 i)} {R : Type} [CommRing R] [Algebra (X.O0 i) R] {κ : GE N →* Rˣ}
  {Q Q' : Finset (PlE D.host)} {V : Fin 2 → PlE D.host}

theorem GlobalTheory.Growth.exists_gens (hT : TameQuotient) {k : ℕ} (hk : ((X.l i ^ k : ℕ) : R) = 0) {x : R}
    (hQ : ∀ v, v ∈ Q' ↔ v ∈ Q ∨ ∃ j, v = V j)
    (hV : ∀ j, ((X.l i : ℕ) : 𝓞 D.host.E) ∉ (V j).asIdeal ∧ V j ∉ Spl i ∧ V j ∉ Q)
    (hn : ∀ j, normV (V j) ≡ 1 [MOD X.l i ^ k])
    (hI : ∀ j, ∀ σ ∈ Ine (F := D.host.E) (N.plOm.1 (V j)), κ σ = 1 ∧
      (ρ σ : Matrix (Fin r) (Fin r) (X.O0 i)).map (algebraMap (X.O0 i) R) = 1)
    (hF : ∀ j, ∃ φ : GE N, IsFrob (N.plOm.1 (V j)) (normV (V j)) φ ∧
      (ρ φ : Matrix (Fin r) (Fin r) (X.O0 i)).map (algebraMap (X.O0 i) R) = 1 ∧ (κ φ : R) - 1 ∣ x)
    {a a' : ℕ} {Φ : Matrix (Fin a) (Fin a) R} {Φ' : Matrix (Fin a') (Fin a') R}
    (h : Represents bkP i ρ κ Q Φ) (h' : Represents bkP i ρ κ Q' Φ') :
    ∃ v : Fin (2 * r) → ((Fin a' → R) ⧸ LinearMap.range Φ'.transpose.mulVecLin), (∀ j, x • v j = 0) ∧
      Nonempty ((((Fin a' → R) ⧸ LinearMap.range Φ'.transpose.mulVecLin) ⧸ Submodule.span R (Set.range v)) ≃ₗ[R]
        ((Fin a → R) ⧸ LinearMap.range Φ.transpose.mulVecLin)) := by sorry
