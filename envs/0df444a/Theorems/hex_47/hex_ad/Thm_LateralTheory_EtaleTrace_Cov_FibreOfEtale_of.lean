-- Prove2me | Theorems.hex_47.hex_ad.Thm_LateralTheory_EtaleTrace_Cov_FibreOfEtale_of
-- name    : LateralTheory.EtaleTrace.Cov.FibreOfEtale_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:17.697447+00:00
-- url     : https://prove2.me/theorems/47ad9b36-5325-4140-bc62-aebab926e2dc
-- title:
--   Cov: Fibre Of Etale of
-- statement:
--   The Cov construction uses the Fibre Of Etale of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FibreOfEtalePf.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FibreOfEtalePf.lean#L25-L34

import Definitions.hex_4e.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_FibrePf
import Definitions.hex_63.hex_40.Def_Development_EtaleCohomology_EtaleTrace_FibreOfEtalePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.FibreOfEtale_of : FibreOfEtale := by sorry
