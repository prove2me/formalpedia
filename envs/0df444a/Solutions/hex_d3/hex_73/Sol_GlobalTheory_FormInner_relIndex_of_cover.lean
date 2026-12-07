-- Prove2me | solution 1 for GlobalTheory.FormInner.relIndex_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:52.152677+00:00
-- url     : https://prove2.me/submissions/4fe514b3-76bb-4572-a56b-3887dbc12475

import Mathlib
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_9f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabMono
import Definitions.hex_9f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetMassEqRelIndexMulMass
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDoubleCosetsConjMaxCompact
import Definitions.hex_6f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantHermitianWeightForm
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
import Definitions.hex_12.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_AddCharThetaLawRearrangementIdentity
import Definitions.hex_eb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabFrame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_61.hex_2a.Thm_GlobalTheory_ClassRefine_mem_stabQ
import Theorems.hex_56.hex_ac.Thm_GlobalTheory_UnimodMass_finite_dc_of_cover
import Theorems.hex_21.hex_6a.Thm_GlobalTheory_UnimodMass_mass_eq_relIndex_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
  Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.CoefDuty GlobalTheory.TwoLattices GlobalTheory.ClassRefine GlobalTheory.ClassPet
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FormInner
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.FormInner
theorem _root_.solution {G : Type} [Group G] {Γ K U : Subgroup G} (hle : K ≤ U) (hc : Cover Γ K)
    (hf : ∀ t, Finite (stabQ Γ U t)) : K.relIndex U ≠ 0 := by
  obtain ⟨S, hS⟩ := hc
  refine (GlobalTheory.UnimodMass.mass_eq_relIndex_mul Γ K U hle (GlobalTheory.UnimodMass.finite_dc_of_cover ⟨S, fun g => ?_⟩)
    fun t => (Equiv.subtypeEquivRight fun _ => mem_stabQ).finite_iff.1 (hf t)).1
  obtain ⟨s, hs, γ, κ, hκ, e⟩ := hS g
  exact ⟨γ, γ.2, s, hs, κ, hκ, e⟩
end GlobalTheory.FormInner
