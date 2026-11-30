-- Prove2me | solution 1 for GlobalTheory.KerStd.WordFree.excl_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:01:47.808518+00:00
-- url     : https://prove2.me/submissions/72fcd58b-f9d8-47ce-88ce-33ecd660c35b

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound
import Theorems.hex_6d.hex_0a.Thm_Formalism_BasicNotions_posPl_inj
import Theorems.hex_35.hex_d8.Thm_Formalism_BasicNotions_posPl_zero
import Theorems.hex_04.hex_84.Thm_Formalism_BasicNotions_positionPlace_conjugate_partner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.InvariantFactorPaths.G7 (lgN)
open Formalism.MainNotions.OrbitPlaces (Pl orbMap orbLoc Ent Shape OrbOK)
open PI.OrbBoundFW
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.WordFree
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.KerStd.WordFree
theorem _root_.solution {p : ℕ} (t : HH D) {e : ℕ} (he : Odd e) (hlt : e < nP D p)
    (hT : IsTopPl D (partner D p t e)) : Excl D p t e := by
  have hpos : 0 < e := he.pos
  have hp : partner D p t e = (false, (partner D p t e).2) := Prod.ext hT.1 rfl
  refine ⟨he, (partner D p t e).2, hT.2, ?_, hpos, hp, ?_⟩
  · intro h
    have h1 : posPl D p (false, t) e = posPl D p (false, t) 0 := by
      rw [posPl_zero, positionPlace_conjugate_partner, hp, h]
    have := posPl_inj D p (false, t) _ _ hlt (by omega) h1
    omega
  · intro e' _ h2 h
    have h1 : posPl D p (false, t) e' = posPl D p (false, t) e := by
      rw [positionPlace_conjugate_partner, positionPlace_conjugate_partner, h, ← hp]
    have := posPl_inj D p (false, t) _ _ (by omega) hlt h1
    omega
end GlobalTheory.KerStd.WordFree
