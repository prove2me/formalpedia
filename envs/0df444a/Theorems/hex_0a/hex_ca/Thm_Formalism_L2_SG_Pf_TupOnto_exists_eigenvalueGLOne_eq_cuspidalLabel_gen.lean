-- Prove2me | Theorems.hex_0a.hex_ca.Thm_Formalism_L2_SG_Pf_TupOnto_exists_eigenvalueGLOne_eq_cuspidalLabel_gen
-- name    : Formalism.L2.SG.Pf.TupOnto.exists_eigenvalueGLOne_eq_cuspidalLabel_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:54:05.134697+00:00
-- url     : https://prove2.me/theorems/0acacd0c-6c45-5404-8ffb-3c0cf417ea94
-- title:
--   Tup Onto: exists eigenvalue GLOne eq cuspidal Label gen
-- statement:
--   The Tup Onto construction uses the exists eigenvalue GLOne eq cuspidal Label gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L466-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L466-L488

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
open Formalism.L2.SG.Saturated
variable {Λ : Submodule (𝓞 E) S.V} (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
  (e f : Fin r → S.V) (L : Submodule (𝓞 E) S.V)
  (hΛeq : Λ = latSpan aa e ⊔ L ⊔ latSpan (fun a => (aa a)⁻¹) f)
  (hee : ∀ a b, S.hT (e a) (e b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
  (hL : ∀ x ∈ L, ∀ a, S.hT (e a) x = 0 ∧ S.hT (f a) x = 0)
  (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ o : 𝓞 E, (o : E) = S.hT x y)
include hΛeq hL hint

theorem Formalism.L2.SG.Pf.TupOnto.exists_eigenvalueGLOne_eq_cuspidalLabel_gen (hUn : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (z : S.V) (hzL : z ∈ L) (hzz : S.hT z z ≠ 0)
    (he_z : ∀ a, S.hT (e a) z = 0) (hprim : ∀ c : E, c • z ∈ Λ → ∃ o : 𝓞 E, (o : E) = c) :
    ∃ y₀ ∈ L, S.hT y₀ z = 1 := by sorry
