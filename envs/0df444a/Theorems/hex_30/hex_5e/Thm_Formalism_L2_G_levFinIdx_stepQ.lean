-- Prove2me | Theorems.hex_30.hex_5e.Thm_Formalism_L2_G_levFinIdx_stepQ
-- name    : Formalism.L2.G.levFinIdx_stepQ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:55.34664+00:00
-- url     : https://prove2.me/theorems/305e002a-a9a5-5f72-a35b-ec8a6298a697
-- title:
--   G: lev Fin Idx step Q
-- statement:
--   The G construction uses the lev Fin Idx step Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FinIdx.lean#L25-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FinIdx.lean#L25-L47

import Definitions.hex_00.hex_1c.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevFinIdxPI
import Definitions.hex_b5.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FinIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.G.levFinIdx_stepQ {hc : CMData F E} {S : HSpace E} {gp : Fin 2 → ℕ} {T f : ℕ} {Q : Finset (HeightOneSpectrum (𝓞 F))}
    (X : Formalism.L2.Herm.StepLevelQ hc S gp T f Q) (hg : ∀ a, gp a ≠ 0) (hT : T ≠ 0) (hloc : LocIdxFin X) :
    LevFinIdx hc S X.Lb X.U := by sorry
