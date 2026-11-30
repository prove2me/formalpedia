-- Prove2me | solution 1 for GlobalTheory.WachUnit.unitPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:29:03.956305+00:00
-- url     : https://prove2.me/submissions/c66f3308-96ab-48a2-864c-a184aa2e78d2

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnitDualParts
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_35.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariant
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitForOfTie
import Theorems.hex_2f.hex_ad.Thm_GlobalTheory_WachUnit_unitFor_of_tie
import Theorems.hex_eb.hex_ad.Thm_GlobalTheory_EtaleExact_finite_OL
import Theorems.hex_9c.hex_12.Thm_GlobalTheory_EtaleExact_isUnit_or_dvd_pow
import Theorems.hex_74.hex_44.Thm_GlobalTheory_EtaleExact_map_ne_top_of_tie
import Theorems.hex_44.hex_26.Thm_GlobalTheory_EtaleExact_sep_RW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachUnit
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
namespace GlobalTheory.WachUnit
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (H : LocHW l P)
    (F : LocFon l P AI H), GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts.UnitPart l P AI H F := by
  intro l _ P AI H F K s LL h
  haveI := GlobalTheory.EtaleExact.finite_OL LL
  haveI : IsNoetherianRing ↥(OL LL) := IsNoetherianRing.of_finite ℤ_[l] ↥(OL LL)
  have hp : (P.PD K).p = l := P.PD_p K
  refine unitFor_of_tie Subtype.val_injective _
    (GlobalTheory.EtaleExact.map_ne_top_of_tie (F.E K s LL h).tie ?_ ?_)
  · rw [hp]
    exact GlobalTheory.EtaleExact.isUnit_or_dvd_pow P LL
  · rw [hp]
    exact GlobalTheory.EtaleExact.sep_RW LL
end GlobalTheory.WachUnit
