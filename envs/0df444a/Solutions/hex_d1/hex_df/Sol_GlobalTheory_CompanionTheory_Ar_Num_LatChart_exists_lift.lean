-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatChart.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:02:44.073523+00:00
-- url     : https://prove2.me/submissions/decf2f3d-2685-4251-a0b6-1386207ae608

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_42.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_pow_smul_sec
import Theorems.hex_0e.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_mem_sec
import Theorems.hex_fa.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_flagStep_eq_span_range
import Theorems.hex_55.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_self_mem_flagStep
import Theorems.hex_7f.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_repr_self_ne_zero
import Theorems.hex_cb.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_gr_le_of_frame
import Theorems.hex_2d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_frameOpen_of_flag
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_f6.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_pow_smul_sec
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_a3.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_mem_sec
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}
variable {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.LatChart
theorem _root_.solution (hgen : IsCptGen ξ) (hle : ∀ q ∈ T, R ≤ regAt ξ q)
    (hprime : ∀ P : Ideal R, P.IsPrime → ∃ q ∈ T, ∀ s : R, s ∉ P ↔ unitAt ξ q (s : Ω))
    (hfrac : ∀ q ∈ T, ∀ a ∈ regAt ξ q, ∃ s ∈ R, unitAt ξ q s ∧ s * a ∈ R)
    (hbasic : ∀ q ∈ T, ∀ V : X.Opens, q.1 ∈ V →
      ∃ f ∈ R, unitAt ξ q f ∧ ∀ q' ∈ T, unitAt ξ q' f → q'.1 ∈ V)
    {L : Lat ξ E} (w : Module.Basis (Fin r) Ω E)
    (hfl : ∀ q ∈ T, ∃ V : X.Opens, q.1 ∈ V ∧ ∃ b : Fin r → E,
      (∀ j, flagStep Ω b j = flagStep Ω w j) ∧ ∀ q' ∈ T, q'.1 ∈ V → L.IsFrameAt b q')
    (i : Fin r) {t : Ω} (ht : ∀ q ∈ T, t ∈ L.gr w i q) :
    ∃ v ∈ sec L T, v ∈ flagStep Ω w (i + 1) ∧ w.repr v i = t := by
  have hv := frameOpen_of_flag w hfl
  let I : Ideal R :=
    { carrier := {s | ∃ v ∈ sec L T, v ∈ flagStep Ω w (i + 1) ∧ w.repr v i = (s : Ω) * t}
      add_mem' := by
        rintro a b ⟨v, hv1, hv2, hv3⟩ ⟨v', hv1', hv2', hv3'⟩
        refine ⟨v + v', add_mem hv1 hv1', add_mem hv2 hv2', ?_⟩
        simp [hv3, hv3', add_mul]
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by simp⟩
      smul_mem' := by
        rintro a b ⟨v, hv1, hv2, hv3⟩
        refine ⟨(a : Ω) • v, mem_sec.2 fun p hp => smul_mem_lat L (hle p hp a.2) (hv1 p hp),
          Submodule.smul_mem _ _ hv2, ?_⟩
        simp [hv3, _root_.mul_assoc] }
  have htop : I = ⊤ := by
    by_contra hI
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨q, hq, hu⟩ := hprime m hm.isPrime
    obtain ⟨V, hqV, b, hst, hfr⟩ := hfl q hq
    have hb := (hfr q hq hqV).1
    have hspan : Submodule.span Ω (Set.range b) = ⊤ := by
      rw [← flagStep_eq_span_range, hst, flagStep_eq_span_range]
      exact w.span_eq
    obtain ⟨β, rfl⟩ : ∃ β : Module.Basis (Fin r) Ω E, ⇑β = b :=
      ⟨Module.Basis.mk hb hspan.ge, Module.Basis.coe_mk _ _⟩
    have hu0 := repr_self_ne_zero w β hst i
    obtain ⟨f, hf, hfu, hfV⟩ := hbasic q hq V hqV
    have hsec : ∀ p ∈ T, unitAt ξ p f → (t / w.repr (β i) i) • β i ∈ L p := fun p hp hup => by
      have hfrp := hfr p hp (hfV p hp hup)
      obtain ⟨c, hc, hct⟩ := gr_le_of_frame w β hfrp hst i (ht p hp)
      have h1 : t / w.repr (β i) i = c := by
        rw [hct]
        field_simp
      rw [h1]
      exact smul_mem_lat L hc (frame_mem hfrp i)
    obtain ⟨N, hN⟩ := exists_pow_smul_sec hgen hle hprime hfrac hbasic hv hf hsec
    have hmem : (⟨f, hf⟩ : R) ^ N ∈ I := by
      refine ⟨f ^ N • (t / w.repr (β i) i) • β i, mem_sec.2 hN, ?_, ?_⟩
      · refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
        rw [← hst]
        exact self_mem_flagStep (⇑β) i
      · simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, SubmonoidClass.coe_pow]
        field_simp
    exact (hu ⟨f, hf⟩).2 hfu (hm.isPrime.mem_of_pow_mem N (hIm hmem))
  obtain ⟨v, hv1, hv2, hv3⟩ : (1 : R) ∈ I := htop ▸ Submodule.mem_top
  exact ⟨v, hv1, hv2, by simpa using hv3⟩
end GlobalTheory.CompanionTheory.Ar.Num.LatChart
