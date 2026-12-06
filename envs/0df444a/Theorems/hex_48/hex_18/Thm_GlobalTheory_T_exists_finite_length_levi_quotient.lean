-- Prove2me | Theorems.hex_48.hex_18.Thm_GlobalTheory_T_exists_finite_length_levi_quotient
-- name    : GlobalTheory.T.exists_finite_length_levi_quotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:43:30.484165+00:00
-- url     : https://prove2.me/theorems/48189cfc-22af-5ceb-ba89-469a29bd3c24
-- title:
--   T: exists finite length levi quotient
-- statement:
--   The T construction uses the exists finite length levi quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteLengthLeviQuotientStatement.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteLengthLeviQuotientStatement.lean#L10-L22

import Mathlib
import Definitions.hex_31.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotient
import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_fa.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotientStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_length_levi_quotient : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (χ : GL (Fin n) k →* ℂˣ), IsOpen {g | χ g = 1} → ∀ (ρ t : ℕ) (h : ρ + t = m),
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (GlobalTheory.SmGL.Levi k (GlobalTheory.SmGL.Two (Fin ρ) (Fin t))) W),
      GlobalTheory.PRep.IsSmooth τ ∧ GlobalTheory.SmGL.HasFiniteLength τ ∧
      ∃ f : GlobalTheory.SmGL.IndSpLower (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum h)) τ →ₗ[ℂ] (Matrix (Fin n) (Fin m) k → ℂ),
        (∀ (g : GL (Fin m) k) (v : GlobalTheory.SmGL.IndSpLower (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum h)) τ),
          f (GlobalTheory.SmGL.parIndLower (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum h)) τ g v) -
              GlobalTheory.SplitWeil.om 1 g (1 : GL (Fin n) k) (f v) ∈
            GlobalTheory.ThetaGLSub.aug m χ ⊔ GlobalTheory.ThetaGLRank.rkSub k n m (ρ + 1)) ∧
        GlobalTheory.ThetaGLRank.rkSub k n m ρ ≤
          GlobalTheory.ThetaGLSub.aug m χ ⊔ GlobalTheory.ThetaGLRank.rkSub k n m (ρ + 1) ⊔ LinearMap.range f := by sorry
