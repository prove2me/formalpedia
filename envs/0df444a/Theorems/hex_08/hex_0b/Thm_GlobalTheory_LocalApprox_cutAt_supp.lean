-- Prove2me | Theorems.hex_08.hex_0b.Thm_GlobalTheory_LocalApprox_cutAt_supp
-- name    : GlobalTheory.LocalApprox.cutAt_supp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:41:29.89125+00:00
-- url     : https://prove2.me/theorems/080b9eb2-9e18-54eb-aebd-b8234b300a30
-- title:
--   Local Approx: cut At supp
-- statement:
--   The Local Approx construction uses the cut At supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L260-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean#L260-L265

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}

theorem GlobalTheory.LocalApprox.cutAt_supp (V : HSp D) (g : GA D V) (s : Finset (HeightOneSpectrum (𝓞 D.host.F))) (i j : Fin V.rank) :
    idemE D s * (Formalism.L2.Theta.mt V (cutAt V g s) - 1) i j = (Formalism.L2.Theta.mt V (cutAt V g s) - 1) i j := by sorry
