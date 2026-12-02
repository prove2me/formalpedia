-- Prove2me | Theorems.hex_21.hex_42.Thm_UpperTheory_Gal_KunnethLefschetz_intFun_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.intFun_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:39:44.371607+00:00
-- url     : https://prove2.me/theorems/21420060-b1c6-5e6c-9d8d-b3a717846f7d
-- title:
--   Kunneth Lefschetz: int Fun holds
-- statement:
--   The Kunneth Lefschetz construction uses the int Fun holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PIntFun.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/PIntFun.lean#L9-L34

import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
import Definitions.hex_e3.hex_5f.Def_Development_EtaleCohomology_EtaleTrace_H0LimitCoherence
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_1d.hex_b6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_PIntFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum

theorem UpperTheory.Gal.KunnethLefschetz.intFun_holds :
    UpperTheory.Gal.KunnethLefschetz.IntFun := by sorry
