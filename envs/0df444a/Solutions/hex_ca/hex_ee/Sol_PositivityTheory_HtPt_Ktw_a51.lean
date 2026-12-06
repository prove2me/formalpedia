-- Prove2me | solution 1 for PositivityTheory.HtPt.Ktw.a51
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:33.344935+00:00
-- url     : https://prove2.me/submissions/967d64e4-4f09-4ad6-97a8-09eab914b5f8

import Mathlib
import Definitions.hex_d0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumTieX
import Definitions.hex_c1.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrictQuotX
import Definitions.hex_3d.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperDevissage
import Definitions.hex_6c.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperQuotDevissageX
import Definitions.hex_28.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperHyperplane
import Definitions.hex_ed.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperHyperplaneMid
import Definitions.hex_58.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapper
import Definitions.hex_82.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperSectionX
import Definitions.hex_5a.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperDiffPoly
import Definitions.hex_8b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZFinite
import Definitions.hex_42.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZExtend
import Definitions.hex_21.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZChartSpan
import Definitions.hex_6d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZChartRing
import Definitions.hex_16.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleCech
import Definitions.hex_0e.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZFamily
import Definitions.hex_e5.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVeryAmpleZTwistX
import Definitions.hex_ef.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSubFamilyTwistPow
import Definitions.hex_07.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechHdegOfSub
import Definitions.hex_3c.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDouble
import Definitions.hex_9d.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZColumns
import Definitions.hex_59.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVeryAmpleZRowsX
import Definitions.hex_25.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleVanish
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_69.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleSnapper
import Definitions.hex_48.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LineBundleTwistVanish
import Definitions.hex_c1.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleHilbert
import Definitions.hex_f9.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleDegree
import Definitions.hex_04.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleDim
import Definitions.hex_f8.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleSecs
import Definitions.hex_16.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountTop
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_9f.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeTail
import Definitions.hex_19.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFiniteSections
import Definitions.hex_7b.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltFinite
import Definitions.hex_91.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMemSupport
import Definitions.hex_67.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
import Definitions.hex_c6.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltKernel
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Definitions.hex_57.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleTwistLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_23.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGeneratedAmple
import Definitions.hex_3f.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleCover
import Definitions.hex_05.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeFinite
import Definitions.hex_b3.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PQuotSectionsFinite
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_b3.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FiniteHZeroOfExact
import Definitions.hex_97.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropTerm
import Definitions.hex_8f.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleEmbedNumbers
import Definitions.hex_80.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PInterNumPoint
import Definitions.hex_9c.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPoint
import Definitions.hex_6f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropHilbW
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_7a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestriction
import Definitions.hex_34.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PLineTwist
import Definitions.hex_82.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestrictTwist
import Definitions.hex_9b.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleEmbedSections
import Definitions.hex_0a.hex_c4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Imports
import Definitions.hex_7d.hex_65.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_A36
import Definitions.hex_61.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Objects
import Theorems.hex_e4.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechZerothCohomologySections_proof_666dbd5f83b0
import Theorems.hex_17.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPoint_proof_36cd01184c2a
import Theorems.hex_62.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPositive_full_f8ebecc6ab06
import Theorems.hex_84.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_LineBundle_tpow_toSubSystem_99110f33f8cb
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055
import Theorems.hex_f2.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_RestrictQuot_proof_c9a9d1e661b6
import Theorems.hex_7d.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictTwist_proof_16e6dc336e3c
import Theorems.hex_56.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Restriction_proof_d94c101ca059
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleEmbed_Sections_proof_7d06fa57fdb3
import Theorems.hex_24.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_cone_of_isHomogeneous_046c5887f5b7
import Theorems.hex_6d.hex_6e.Thm_PositivityTheory_HtPt_Ktw_a29
import Theorems.hex_27.hex_da.Thm_PositivityTheory_HtPt_Ktw_a49
import Theorems.hex_35.hex_cc.Thm_PositivityTheory_HtPt_Ktw_a5
import Theorems.hex_43.hex_7f.Thm_PositivityTheory_HtPt_Ktw_a50
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u v w
section Lemmas
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Lemmas
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u v w
section Lemmas
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Lemmas
end
end GroundTheory.Heights₂.Heights.Kleiman
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ktw
theorem solution :
    GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.HilbW.Statement.{0, 0} := open GroundTheory.Heights₂.Heights.Kleiman in by
  intro k _ Ω _ _ N x Nb pp e hNb hpp
  obtain ⟨r, h, hh⟩ := hNb
  obtain ⟨j, hXj⟩ := hpp.relevant
  have hj : x j ≠ 0 := by
    intro h0
    apply hXj
    apply hpp.le
    rw [primeOf_eq, RingHom.mem_ker, cone_of_isHomogeneous x (MvPolynomial.isHomogeneous_X k j)]
    simp [h0]
  obtain ⟨hP, hPy⟩ := PrimeFiltration.Point.proof k Ω N x pp hpp.isPrime hpp.homog hpp.le j hj hXj
  obtain ⟨K', _, _, ψ, hker⟩ : ∃ (K' : Type) (_ : Field K') (_ : Algebra k K')
      (ψ : chartRing k x (singleChart hj) →ₐ[k] K'), RingHom.ker ψ = chartPrime pp hj := by
    let R := chartRing k x (singleChart hj)
    let P := chartPrime pp hj
    haveI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    refine ⟨FractionRing (R ⧸ P), inferInstance, inferInstance,
      (IsScalarTower.toAlgHom k (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mkₐ k P), ?_⟩
    ext z
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [← map_zero (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))),
      (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))).eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hy : primeOf (fun i => ψ (ratio hj i)) = pp := hPy K' ψ hker
  have hxy : ∀ i, ψ (ratio hj i) ≠ 0 → x i ≠ 0 := by
    intro i hi h0
    apply hi
    have h1 : ratio (S := k) hj i = 0 := Subtype.ext (by simp [ratio, h0])
    rw [h1, map_zero]
  have hy0 : (fun i => ψ (ratio hj i)) ≠ 0 := by
    intro h0
    have h1 : ratio (S := k) hj j = 1 := Subtype.ext (by simp [ratio, hj])
    have h2 : ψ (ratio hj j) = 0 := congrFun h0 j
    rw [h1, map_one] at h2
    exact one_ne_zero h2
  obtain ⟨Q', ρ, hρ, hQ'h, -⟩ :=
    Restriction.proof k Ω N x Nb r h hh pp hpp.isPrime hpp.homog hpp.le j hj hXj K' ψ hker hxy
  have hle : primeOf x ≤ primeOf (fun i => ψ (ratio hj i)) := hy ▸ hpp.le
  have hpow : ∀ m : ℕ, ∃ ρm : Ω → K',
      RestrictData (Nb.tpow m).toSubSystem hxy (Q'.tpow m).toSubSystem ρm := by
    intro m
    induction m with
    | zero =>
      rw [LineBundle.tpow_toSubSystem, LineBundle.tpow_toSubSystem]
      exact RestrictTwist.proof.1 k Ω N x K' (fun i => ψ (ratio hj i)) hxy hle 0
    | succ n ih =>
      obtain ⟨ρn, hn⟩ := ih
      obtain ⟨ρ', h'⟩ := RestrictTwist.proof.2 k Ω N x K' (fun i => ψ (ratio hj i)) hxy (Nb.tpow n) Nb (Q'.tpow n) Q' ρn ρ hn hρ
      refine ⟨ρ', ?_⟩
      rw [LineBundle.tpow_toSubSystem, LineBundle.tpow_toSubSystem]
      rw [LineBundle.tpow_toSubSystem, LineBundle.tpow_toSubSystem] at h'
      exact h'
  have hsub : IsSubvar (fun i => ψ (ratio hj i)) pp e := ⟨hpp.isPrime, hpp.homog, hy.le, hpp.relevant, hpp.dim⟩
  have hsub' : IsSubvar (fun i => ψ (ratio hj i)) (primeOf (S := k) (fun i => ψ (ratio hj i))) e := by rw [hy]; exact hsub
  obtain ⟨hsubh, hnum⟩ := a49 k K' N (fun i => ψ (ratio hj i)) Q' r (ρ ∘ h) hQ'h e hsub'
  have hres := a5 k Ω N x K' (fun i => ψ (ratio hj i)) hxy hle pp e hsub (fun _ => Nb) (fun _ => Q') (fun _ => ρ) (fun _ => hρ)
  have hI0 : (interNum pp fun _ : Fin e => Nb.toSubSystem) =
      interNum (primeOf (ρ ∘ h)) fun _ : Fin e => twistSys k (ρ ∘ h) 1 := by
    rw [← hres, ← hnum, hy]
  have hdim : ∀ m : ℕ, Module.finrank k ((twistMul Nb.toSubSystem m 0).quotH
      ((twistMul Nb.toSubSystem m 0).twist (idealSys x pp)) 0) =
      Module.finrank k (twistSys k (ρ ∘ h) m).secs := by
    intro m
    obtain ⟨ρm, hm⟩ := hpow m
    obtain ⟨e1⟩ := PrimeFiltration.RestrictQuot.proof k Ω N x pp hpp.isPrime hpp.homog hpp.le j hj hXj
      K' ψ hker hxy (Nb.tpow m) (Q'.tpow m) ρm hm 0 0
    obtain ⟨e2⟩ := CechZerothCohomologySections.proof k K' N (fun i => ψ (ratio hj i)) K' ((Q'.tpow m).toSubSystem.twist (twistSys k (fun i => ψ (ratio hj i)) 0)) hy0
    have h3 := VeryAmpleEmbed.Sections.proof k K' N (fun i => ψ (ratio hj i)) Q' r (ρ ∘ h) hy0 hQ'h m
    have h4 : twistMul Nb.toSubSystem m 0 = (Nb.tpow m).toSubSystem.twist (twistSys k x 0) := by
      rw [LineBundle.tpow_toSubSystem]
      rfl
    rw [h4, e1.finrank_eq, e2.finrank_eq, SubSystem.twist_twistSys_zero, LineBundle.tpow_toSubSystem, h3]
  rcases e with _ | e
  · obtain ⟨-, hev1, hev2⟩ := HilbertPoint.proof k K' r (ρ ∘ h) hsubh
    have hpt := a50 k K' r (ρ ∘ h) hsubh (fun _ => twistSys k (ρ ∘ h) 1)
    refine ⟨0, ?_⟩
    filter_upwards [hev1, hev2] with m h1 h2
    rw [hdim m, h2, h1, hI0, hpt]
    simp
  · obtain ⟨⟨C, hC⟩, -, hev2⟩ := HilbertPositive.full k K' r (ρ ∘ h) (e + 1) (by omega) hsubh
    have htie := a29 k K' r (ρ ∘ h) (e + 1) (primeOf (ρ ∘ h)) (fun _ => 1) hsubh
    have hI : (interNum pp fun _ : Fin (e + 1) => Nb.toSubSystem) =
        GroundTheory.Heights₂.Heights.NumbersDVR.intNum k (primeOfOne (ρ ∘ h)) fun (_ : Fin (e + 1)) (_ : Unit) => (1 : ℤ) := by
      rw [hI0]
      exact htie
    refine ⟨C, ?_⟩
    filter_upwards [hC, hev2, Filter.eventually_gt_atTop 0] with m h1 h2 hm
    rw [hdim m, h2, hI]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc _ ≤ C * (m : ℝ) ^ (e + 1 - 1) := h1
      _ = C * (m : ℝ) ^ (e + 1) / m := by
        rw [Nat.add_sub_cancel, pow_succ]
        field_simp
