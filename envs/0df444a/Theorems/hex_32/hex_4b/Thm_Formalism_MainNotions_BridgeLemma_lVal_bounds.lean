-- Prove2me | Theorems.hex_32.hex_4b.Thm_Formalism_MainNotions_BridgeLemma_lVal_bounds
-- name    : Formalism.MainNotions.BridgeLemma.lVal_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:57:55.743444+00:00
-- url     : https://prove2.me/theorems/324b83b2-c3ff-58e2-942b-5b1452bd7e7e
-- title:
--   Bridge Lemma: l Val bounds
-- statement:
--   The Bridge Lemma construction uses the l Val bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/MinkowskiDividesFactorialOfBound.lean#L146-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/MinkowskiDividesFactorialOfBound.lean#L146-L159

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.BridgeLemma.lVal_bounds (D : D7) (j : ℕ) (hj : 3 ≤ j) :
    ((Formalism.HermitianLatticeCounting.LatticeSumBounds.zetaR j) ^ D.R.f)⁻¹ ≤ Formalism.HermitianLatticesTheory.lValEta D.host.E j ∧
      Formalism.HermitianLatticesTheory.lValEta D.host.E j ≤ (Formalism.HermitianLatticeCounting.LatticeSumBounds.zetaR j) ^ D.R.f := by sorry
