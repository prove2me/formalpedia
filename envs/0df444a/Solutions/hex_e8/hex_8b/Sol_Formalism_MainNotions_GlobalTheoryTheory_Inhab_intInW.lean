-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.intInW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:48:33.932269+00:00
-- url     : https://prove2.me/submissions/113e9e3a-8ab5-4e82-891f-3930187b8e8e

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Theorems.hex_2f.hex_e5.Thm_P2M_Formalism_BasicNotions_Examples__Tame_val_eq_210212283d05


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Inhab
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) : IntInW D w := by
  intro z
  show (0 : WithTop ℤ) ≤ D.what₂.places.val w (z : D.what₂.LL)
  by_cases hz : (z : D.what₂.LL) = 0
  · rw [hz, AddValuation.map_zero]; exact le_top
  rw [D.val_eq w _ hz]
  have h1 : (D.plEq w).valuation D.what₂.LL (z : D.what₂.LL) ≤ 1 :=
    IsDedekindDomain.HeightOneSpectrum.valuation_le_one (D.plEq w) z
  have h0 : (D.plEq w).valuation D.what₂.LL (z : D.what₂.LL) ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  have h2 : WithZero.log ((D.plEq w).valuation D.what₂.LL (z : D.what₂.LL)) ≤ 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_le_log h0 one_ne_zero).mpr h1
  have h3 : (0 : ℤ) ≤ vAdd (D.plEq w) (z : D.what₂.LL) := by unfold vAdd; omega
  exact_mod_cast h3
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
