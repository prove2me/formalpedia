-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.capU_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:02:29.595313+00:00
-- url     : https://prove2.me/submissions/945cd15d-ded4-4b40-ad5e-901a8032cbe6

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_8a.hex_3b.Thm_Formalism_MainNotions_AuxBlock8_Pf_basics
import Theorems.hex_b3.hex_85.Thm_Formalism_MainNotions_AuxBlock8_Pf_fill_ge_one
import Theorems.hex_66.hex_12.Thm_Formalism_MainNotions_AuxBlock8_Pf_kaJ_nonneg
import Theorems.hex_98.hex_a8.Thm_Formalism_MainNotions_AuxBlock8_Pf_kaJ_le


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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (b : HH D → ℤ) (hb : ∀ t ∈ D.host.TT, L.sc.b' ≤ (b t : ℝ))
    (p j : ℕ) (hj : j ∈ SizeData₂.lifts D) (s : HH D) (e : ℕ) :
    0 ≤ capU X b p j s e ∧ capU X b p j s e ≤ fill X b j (partner D p s e) + cG L := by
  obtain ⟨_, _, hSc, _⟩ := basics P
  have h1 := fill_ge_one P X b hb j (partner D p s e)
  have h2 := kaJ_le P j hj
  have h3 := kaJ_nonneg (D := D) j hj
  unfold capU fillG cG
  constructor <;> linarith
end Formalism.MainNotions.AuxBlock8.Pf
