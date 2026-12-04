-- Prove2me | Theorems.hex_40.hex_60.Thm_Formalism_MainNotions_family_of_global_sources
-- name    : Formalism.MainNotions.family_of_global_sources
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:25:52.927152+00:00
-- url     : https://prove2.me/theorems/4060ecdb-9a8f-5a48-aa96-c60f9e5a65a1
-- title:
--   Main Notions: family of global sources
-- statement:
--   The Main Notions construction uses the family of global sources property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LinkMin.lean#L793-L815
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LinkMin.lean#L793-L815

import Definitions.hex_cd.hex_4d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfPartStatementsWithDelta
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_5e.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveExplicitHolds
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_31.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesMin
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
variable {eps : ℝ}

theorem Formalism.MainNotions.family_of_global_sources (Fm : FamP eps) (Cabs CH C0 : ℝ) (hCabs : 0 ≤ Cabs) (hCH : 0 < CH) (hC0 : 3 ≤ C0)

    (h2U : flipTwoThree.fam0 Fm StandardLattice.VolumeRatio₂) (h2v0 : flipTwoThree.fam0 Fm StandardLattice.DefiniteVolumeEqMass)

    (h3S : flipTwoThree.fam0 Fm StandardLattice.DiscreteSeriesDegreeBoundsOfGap) (hWK : DiscreteSeriesWeylDimension.WeylForK) (hLK : DiscreteSeriesWeylDimension.LowKMultOne) (tDs : flipTwoThree.fam0 Fm StandardLattice.DsigEx)

    (hCS : flipTwoThree.fam0 Fm flipTwoThree.ColSlopeEq) (hSMx : flipTwoThree.fam0 Fm flipTwoThree.SlopeMaxGiven)
    (tCV : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u))

    (hW : FamU Fm fun D u => Nonempty (product_first_zeroth_parts.FreeT D u)) (hμ : FamU Fm product_first_zeroth_parts.SlopeLine) (hB : FamU Fm product_first_zeroth_parts.LemB)

    (hI : FamU Fm product_first_zeroth_parts.IntAtT) (hFi : FamU Fm product_first_zeroth_parts.FiSt) (hX : FamU Fm product_first_zeroth_parts.CrossDia) (hU : FamU Fm product_first_zeroth_parts.UnfAll) :
    TuSize Fm → LinkGLOBAL7 Fm Cabs CH C0 Cabs 0 := by sorry
