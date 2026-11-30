-- Prove2me | Theorems.hex_39.hex_99.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_Lf_mat
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.Lf_mat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:18.539455+00:00
-- url     : https://prove2.me/theorems/399960a1-3591-5369-b697-463639e3f5ce
-- title:
--   Trace Integrality Alt: Lf mat
-- statement:
--   The Trace Integrality Alt construction uses the Lf mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L331-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L331-L347

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
variable (I : Formalism.MainNotions.S.AutInst)

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.Lf_mat {d₁ d₂ : ℕ}
    (H₁ : ∀ y ∈ I.Lf, ∀ i, (d₁ : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) * y i ∈ Formalism.MainNotions.S.IntAf I.F I.E)
    (H₂ : ∀ y : Fin I.n → I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F,
      (∀ i, y i ∈ Formalism.MainNotions.S.IntAf I.F I.E) → (d₂ : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) • y ∈ I.Lf)
    (m : ℕ) (M : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F))
    (hM : ∀ i j, (m : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) * M i j ∈ Formalism.MainNotions.S.IntAf I.F I.E)
    (y : Fin I.n → I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) (hy : y ∈ I.Lf) :
    ((m * d₁ * d₂ : ℕ) : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) • (M *ᵥ y) ∈ I.Lf := by sorry
