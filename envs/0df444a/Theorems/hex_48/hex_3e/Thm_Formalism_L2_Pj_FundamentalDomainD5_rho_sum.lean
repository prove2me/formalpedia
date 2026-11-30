-- Prove2me | Theorems.hex_48.hex_3e.Thm_Formalism_L2_Pj_FundamentalDomainD5_rho_sum
-- name    : Formalism.L2.Pj.FundamentalDomainD5.rho_sum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:36:10.590595+00:00
-- url     : https://prove2.me/theorems/483ef0e1-acef-4a93-930a-fd6a479dce5b
-- title:
--   Fundamental Domain D5: rho sum
-- statement:
--   The Fundamental Domain D5 construction uses the rho sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/RhoDotSelf.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/RhoDotSelf.lean#L35-L40

import Mathlib
import Definitions.hex_b4.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_RhoDotSelf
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
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FundamentalDomainD5
open Matrix ComplexConjugate
variable {ι : Type} [Fintype ι] {r N : ℕ} (eqv : Fin N ≃ ι × Fin r × Fin 2)

theorem Formalism.L2.Pj.FundamentalDomainD5.rho_sum {κ : Type} (s : Finset κ) (w : κ → ι → Fin r → ℂ) :
    rho eqv (∑ j ∈ s, w j) = ∑ j ∈ s, rho eqv (w j) := by sorry
