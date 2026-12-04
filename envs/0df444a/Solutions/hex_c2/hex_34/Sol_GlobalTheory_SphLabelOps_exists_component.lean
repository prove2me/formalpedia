-- Prove2me | solution 1 for GlobalTheory.SphLabelOps.exists_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:02:41.001309+00:00
-- url     : https://prove2.me/submissions/ff66b525-a165-4e6a-81cd-3e03e4f19b4d

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_8d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletedLatticeBasisAtPrime
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHyperspecialDoubleCosetOfElementaryDivisor
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_8c.Thm_GlobalTheory_HostAdeleIso_exists_finiteAdele_equiv
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_a6.hex_ab.Thm_GlobalTheory_IdemSupport_inv_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphLabelOps
open Formalism.L2.NTheta GlobalTheory.IdemSupport GlobalTheory.LatLocBasis
variable {D : D7} {P : HeightOneSpectrum (𝓞 D.host.E)} {e f : Formalism.L2.Theta.AE D}
set_option maxHeartbeats 800000
namespace GlobalTheory.SphLabelOps
theorem _root_.solution (he : e * e = e) (h : Comparison₂ P e) :
    ∃ (φ : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E →+* P.adicCompletion D.host.E)
      (s : P.adicCompletion D.host.E → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E),
      (∀ t, φ (s t) = t) ∧ φ (finPart D e) = 1 ∧ (∀ x y, φ x = φ y → finPart D e * x = finPart D e * y) ∧
      (∀ x ∈ intAE D, φ x ∈ Formalism.UG.Ov D.host.E P) ∧ (∀ t ∈ Formalism.UG.Ov D.host.E P, s t ∈ intAE D) ∧
      ∀ x : D.host.E, φ (finPart D (incA D x)) = algebraMap D.host.E _ x := by
  classical
  obtain ⟨ι, i1, i2, -⟩ := GlobalTheory.HostAdeleIso.exists_finiteAdele_equiv D
  have hee : finPart D e * finPart D e = finPart D e := by rw [← RingHom.map_mul, he]
  have ev : ∀ a b Q, ι (a * b) Q = ι a Q * ι b Q := fun a b Q => by rw [map_mul]; rfl
  have inc : ∀ (x : D.host.E) Q, ι (finPart D (incA D x)) Q = algebraMap D.host.E _ x := fun x Q =>
    congrArg (fun z : FiniteAdeleRing (𝓞 D.host.E) D.host.E => z Q) (i1 x)
  have one : ∀ Q, ι (finPart D e) Q ≠ 0 → ι (finPart D e) Q = 1 := fun Q h0 =>
    mul_left_cancel₀ h0 (by rw [← ev, hee, mul_one])
  have nint : ∀ x : 𝓞 D.host.E, x ≠ 0 → (x ∈ P.asIdeal ↔ ∃ Q, ι (finPart D e) Q ≠ 0 ∧ x ∈ Q.asIdeal) := by
    intro x hx
    rw [h x hx, i2, not_forall]
    refine exists_congr fun Q => ?_
    rw [RingHom.map_mul, ev, inc]
    by_cases h0 : ι (finPart D e) Q = 0
    · rw [h0, zero_mul, map_zero]
      exact iff_of_false (fun h => h zero_le_one) (fun h => h.1 rfl)
    · rw [one Q h0, one_mul]
      exact ((inv_mem_iff Q hx).not.trans not_not).trans (and_iff_right one_ne_zero).symm
  have h1 : ∀ Q, ι (finPart D e) Q ≠ 0 → Q = P := fun Q hQ => eq_of_le fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    · exact (nint x hx0).2 ⟨Q, hQ, hx⟩
  have h2 : ι (finPart D e) P = 1 := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
    obtain ⟨Q, hQ, -⟩ := (nint x hx0).1 hx
    obtain rfl := h1 Q hQ
    exact one _ hQ
  have s1 : ∀ t, singleV D.host.E P t P = t := fun t =>
    Pi.single_eq_same (M := fun w : HeightOneSpectrum (𝓞 D.host.E) => w.adicCompletion D.host.E) P t
  have s2 : ∀ t Q, Q ≠ P → singleV D.host.E P t Q = 0 := fun t Q hQ =>
    Pi.single_eq_of_ne (M := fun w : HeightOneSpectrum (𝓞 D.host.E) => w.adicCompletion D.host.E) hQ t
  refine ⟨(Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.E P).toRingHom.comp ι.toRingHom, fun t => ι.symm (singleV D.host.E P t),
    fun t => ?_, h2, fun x y hxy => ι.injective (FiniteAdeleRing.ext _ fun Q => ?_), fun x hx => (i2 x).1 hx P,
    fun t ht => (i2 _).2 fun Q => ?_, fun x => inc x P⟩
  · show ι (ι.symm _) P = t
    rw [ι.apply_symm_apply, s1]
  · rw [ev, ev]
    by_cases h0 : ι (finPart D e) Q = 0
    · rw [h0, zero_mul, zero_mul]
    · obtain rfl := h1 Q h0
      have : ι x Q = ι y Q := hxy
      rw [this]
  · rw [ι.apply_symm_apply]
    by_cases hQ : Q = P
    · subst hQ
      rw [s1]; exact ht
    · rw [s2 t Q hQ, map_zero]; exact zero_le_one
end GlobalTheory.SphLabelOps
