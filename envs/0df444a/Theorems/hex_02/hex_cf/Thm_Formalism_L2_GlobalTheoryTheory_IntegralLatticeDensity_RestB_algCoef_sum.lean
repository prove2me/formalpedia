-- Prove2me | Theorems.hex_02.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_algCoef_sum
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.algCoef_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:39:57.463511+00:00
-- url     : https://prove2.me/theorems/02cfacd8-74b9-5c48-9b3d-1ed2d1564ede
-- title:
--   Rest B: alg Coef sum
-- statement:
--   The Rest B construction uses the alg Coef sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsIntegralOfMemQbar.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsIntegralOfMemQbar.lean#L50-L64

import Mathlib
import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkEquationAllPlaces
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.algCoef_sum {ι : Type*} [Fintype ι] (r : ι → ℂ) (hr : ∀ k, r k ∈ Qbar) (F : ι → VC D N N' → ℂ)
    (hF : ∀ k (m : ℕ), ContDiff ℂ m (F k)) (hA : ∀ k, AlgCoef D (F k)) :
    AlgCoef D (fun z => ∑ k, r k * F k z) := by sorry
