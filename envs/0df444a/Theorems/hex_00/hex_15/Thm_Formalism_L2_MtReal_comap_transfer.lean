-- Prove2me | Theorems.hex_00.hex_15.Thm_Formalism_L2_MtReal_comap_transfer
-- name    : Formalism.L2.MtReal.comap_transfer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:36:10.047199+00:00
-- url     : https://prove2.me/theorems/00150fb5-a2a8-5406-ab2d-f7a531645591
-- title:
--   Mt Real: comap transfer
-- statement:
--   The Mt Real construction uses the comap transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/Checks.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/Checks.lean#L27-L38

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2

theorem Formalism.L2.MtReal.comap_transfer {D : D7} {μ : D.what₂.Tup} {j : ℕ} (m : MtReal D μ j)
    (φ : D.what₂.Mt μ j ≃ₗ[ℂ] D.what₂.Mt μ j) (S : Submodule ℂ (GAf D.host.E D.R.nV → m.wt.W)) :
    S.comap (MtReal.transfer m φ).real = (S.comap m.real).map φ.symm.toLinearMap := by sorry
