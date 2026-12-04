-- Prove2me | Theorems.hex_0c.hex_49.Thm_Formalism_MainNotions_G_CmpJ_PValIntN_le_dual_chart
-- name    : Formalism.MainNotions.G.CmpJ.PValIntN.le_dual_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:29:21.619994+00:00
-- url     : https://prove2.me/theorems/0c494411-12bc-5bff-9fef-5bbfc61a05b0
-- title:
--   PVal Int N: le dual chart
-- statement:
--   The PVal Int N construction uses the le dual chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypVin.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypVin.lean#L20-L37

import Definitions.hex_12.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_IntAtJIffN
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_c7.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_ColSpanMulUnit
import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PValIntN
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.MainNotions.G.CmpJ.PValIntN.le_dual_chart {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))} {i : ℕ} {hi : i ≤ D.R.m} {cl : Type}
    {stab : cl → Type} [∀ c, Group (stab c)] {lat : cl → Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E)}
    (K : LevelChart D T bad i hi stab lat) (c : cl) :
    ∀ x ∈ lat c, x ∈ dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (lat c) := by sorry
