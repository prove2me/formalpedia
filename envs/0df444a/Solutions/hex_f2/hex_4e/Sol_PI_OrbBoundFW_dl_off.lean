-- Prove2me | solution 1 for PI.OrbBoundFW.dl_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:28:33.984985+00:00
-- url     : https://prove2.me/submissions/50a2da7d-1935-421f-8ffa-7a3b22577357

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution {E : Ent D} {p : ℕ} [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) (i : ℕ) (z : Pl D)
    (Th : MvPowerSeries (ZMod (nP D p) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[p])
    (s : ZMod (nP D p)) (hs : s ∉ (orbLoc E p h u i z Th).TT) :
    ((orbLoc E p h u i z Th).Dl s : ℝ) = ((D.R.k : ℝ) - 1) * wOrb D p i z s + eOrb E p u i z s := by
  have ht : ¬ IsTopPl D (orbMap D p z s) := fun ht => hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
  have hsz : ((orbLoc E p h u i z Th).Dl s : ℝ) = E.size u i (orbMap D p z s) := by
    have h1 : (orbLoc E p h u i z Th).Dl s = (E.nu u i (orbMap D p z s)).cells.card := by
      unfold Formalism.MainNotions.product_zeroth_first_parts.Loc.Dl
      split_ifs with hh
      · exact absurd hh hs
      · rfl
    rw [h1]
    rfl
  rw [hsz]
  unfold eOrb
  rw [if_neg ht]
  ring
end PI.OrbBoundFW
