-- Prove2me | solution 1 for GlobalTheory.IdemSupport.isConjPl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:18.573958+00:00
-- url     : https://prove2.me/submissions/458b6172-7b4f-4bd1-b028-a7c6897b119f

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Theorems.hex_b0.hex_ce.Thm_GlobalTheory_IdemSupport_cO_coe
import Theorems.hex_40.hex_89.Thm_GlobalTheory_IdemSupport_cO_cO
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_IdemSupport_mem_cP
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IdemSupport
variable {D : D7}
namespace GlobalTheory.IdemSupport
theorem _root_.solution (P P' : HeightOneSpectrum (𝓞 D.host.E)) : Formalism.IndefR.Lev.IsConjPl P P' ↔ P' = cP P := by
  constructor
  · intro h
    refine (eq_of_le fun x hx => ?_).symm
    obtain ⟨c, hc, e⟩ := h _ ((mem_cP P x).1 hx)
    have : c = x := by
      apply RingOfIntegers.ext
      rw [e, cO_coe, star_star]
    exact this ▸ hc
  · rintro rfl c hc
    exact ⟨cO D c, by rw [mem_cP, cO_cO]; exact hc, rfl⟩
end GlobalTheory.IdemSupport
