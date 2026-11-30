-- Prove2me | solution 1 for Formalism.L2.S.S7.UnfoldingVolume.classReps_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:19:35.808374+00:00
-- url     : https://prove2.me/submissions/fff59748-d8a3-4bce-a8d8-78d6c09b7408

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_03.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FundamentalDomainTransfer_IsFundamentalDomainOfIsFundDom
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
import Theorems.hex_a7.hex_c9.Thm_Formalism_L2_S_S7_UnfoldingVolume_gff_lift
import Theorems.hex_8a.hex_9c.Thm_PI_WAU_kset_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.FundamentalDomainUnfolding
open scoped ENNReal Pointwise Classical
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.UnfoldingVolume
variable (I : AutInst)
namespace Formalism.L2.S.S7.UnfoldingVolume
theorem _root_.solution (hB : Formalism.L2.SG.LitS.BorelClassFinite) : ∃ ys : Finset I.Gf, ClassReps I ys := by
  obtain ⟨S, hS⟩ := hB I (PI.WAU.Ksub I) (PI.WAU.kset_open I)
  refine ⟨S.image fun s => (Quotient.mk (clsSetoid I) s).out, ?_, ?_⟩
  · intro x
    obtain ⟨γ0, hγ0, s, hs, u, hu, hx⟩ := hS x
    obtain ⟨γ, hγ, hγe⟩ := gff_lift I γ0 hγ0
    obtain ⟨δ, hδ, k, hk, hks⟩ := (Quotient.mk_out (s := clsSetoid I) s)
    set o := (Quotient.mk (clsSetoid I) s).out with ho
    refine ⟨γ * δ, rrg_mul_mem I hγ hδ, o, Finset.mem_image_of_mem _ hs, k * (u : I.Gf), kmul I hk hu, ?_⟩
    rw [hx, hks, ← hγe]
    show γ.2 * (δ.2 * _ * k) * u = γ.2 * δ.2 * _ * (k * u)
    group
  · intro y hy y' hy' hrel
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hy'
    have h := Quotient.sound (s := clsSetoid I) hrel
    rw [Quotient.out_eq, Quotient.out_eq] at h
    rw [h]
end Formalism.L2.S.S7.UnfoldingVolume
