-- Prove2me | Theorems.hex_27.hex_ec.Thm_DiscreteGroups_T1_G_Top_ae
-- name    : DiscreteGroups.T1.G.Top_ae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:09:18.808781+00:00
-- url     : https://prove2.me/theorems/27ec1d42-817c-5a36-9da8-ee13569501e0
-- title:
--   G: Top ae
-- statement:
--   The G construction uses the Top ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClos.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClos.lean#L55-L57

import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Definitions.hex_d3.hex_67.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosSt
import Definitions.hex_ef.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSmoothModuleUnique
import Definitions.hex_29.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalisedCuspFormL2Bounded
import Definitions.hex_1f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantOfLieOneLEqZero
import Definitions.hex_3e.hex_a6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClos
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH borelSpace_H
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (D : Dom E n 0)

theorem DiscreteGroups.T1.G.Top_ae (hn : 1 ≤ n) (u : ℝ → ℂ) (hu : Continuous u) (hs : HasCompactSupport u)
    (F : L2 (latticeGL E n) (muG D)) : (Top D hn u hu hs F : H E n 0 → ℂ) =ᵐ[D.ν] Tf D u F := by sorry
