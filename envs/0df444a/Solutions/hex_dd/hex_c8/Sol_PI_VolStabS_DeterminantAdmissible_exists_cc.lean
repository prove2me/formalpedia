-- Prove2me | solution 1 for PI.VolStabS.DeterminantAdmissible.exists_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:36:59.974038+00:00
-- url     : https://prove2.me/submissions/28e0d3e6-c782-4670-afb4-3be089e5d342

import Mathlib
import Definitions.hex_63.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvSt
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_db.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoPolish
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Theorems.hex_01.hex_ce.Thm_PI_VolStabS_DeterminantAdmissible_isClopen_translate
import Theorems.hex_a1.hex_31.Thm_PI_VolStabS_DeterminantAdmissible_isCompact_translate
import Theorems.hex_58.hex_7a.Thm_PI_VolStabS_DeterminantAdmissible_mem_translate
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  PI.VolStabS.PositiveNearLattice MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace PI.VolStabS.DeterminantAdmissible
theorem _root_.solution {W : Set (Fv F v)} (hW : IsOpen W) {t : Fv F v} (ht : t ∈ W) :
    ∃ C, IsClopen C ∧ IsCompact C ∧ t ∈ C ∧ C ⊆ W := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 (hW.mem_nhds ht)
  have hB : IsClopen ((Homeomorph.subRight t) ⁻¹' {x : Fv F v | Valued.v.restrict x < (γ : _)}) :=
    (Valued.isClopen_ball _ _).preimage (Homeomorph.subRight t).continuous
  refine ⟨(Homeomorph.subRight t) ⁻¹' {x : Fv F v | Valued.v.restrict x < (γ : _)} ∩
      (Homeomorph.subRight t) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v)),
    hB.inter (isClopen_translate v t), (isCompact_translate v t).inter_left hB.isClosed,
    ⟨?_, mem_translate v t⟩, fun y hy => hγ hy.1⟩
  show Valued.v.restrict (t - t) < (γ : _)
  rw [sub_self, map_zero]
  exact zero_lt_iff.2 (Units.ne_zero γ)
end PI.VolStabS.DeterminantAdmissible
