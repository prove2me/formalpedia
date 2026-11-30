-- Prove2me | Theorems.hex_43.hex_c1.Thm_LateralTheory_EtaleTrace_Cov_GenInPf_pg_res
-- name    : LateralTheory.EtaleTrace.Cov.GenInPf.pg_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:12.48469+00:00
-- url     : https://prove2.me/theorems/43c14e0d-fc4f-508f-80e0-de9fc677fb6f
-- title:
--   Gen In Pf: pg res
-- statement:
--   The Gen In Pf construction uses the pg res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L19-L24

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
import Definitions.hex_31.hex_79.Def_Development_EtaleCohomology_EtaleTrace_GenOfAwayPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}

theorem LateralTheory.EtaleTrace.Cov.GenInPf.pg_res {X : Scheme.{0}} [IsIntegral X] (ι : X ⟶ PN k N) {U V : (PN k N).Opens} (hVU : V ≤ U)
    (hV : genericPoint X ∈ ι ⁻¹ᵁ V) (hU : genericPoint X ∈ ι ⁻¹ᵁ U) (s : Γ(PN k N, U)) :
    pg ι V hV ((PN k N).presheaf.map (homOfLE hVU).op s) = pg ι U hU s := by sorry
