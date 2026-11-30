-- Prove2me | solution 1 for GlobalTheory.HTW.Rec.inertUnr_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:33:27.550668+00:00
-- url     : https://prove2.me/submissions/dded0b5f-cdad-442c-938b-2e78300a3222

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
namespace GlobalTheory.HTW.Rec
theorem _root_.solution (D : D7) (p : ℕ) : InertUnr D p ↔
    Ne p 2 ∧ p ≠ D.host.q ∧ p ≠ D.host.d ∧ jacobiSym (-(D.host.d : ℤ)) p ≠ 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rintro rfl
    exact h1 (Nat.mem_primeFactors.2 ⟨Nat.prime_two,
      (dvd_pow_self 2 (Nat.succ_ne_zero _)).trans D.host.tower_dvd, D.host.QS_pos.ne'⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h2.2.2 ?_, h2⟩
    have h' := Nat.mem_primeFactors.1 h
    exact D.host.QS_split p h'.1 h1 h'.2.1
end GlobalTheory.HTW.Rec
