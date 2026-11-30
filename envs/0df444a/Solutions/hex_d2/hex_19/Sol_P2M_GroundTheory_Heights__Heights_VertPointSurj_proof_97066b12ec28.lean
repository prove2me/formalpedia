-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VertPointSurj_proof_97066b12ec28
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:46:16.32607+00:00
-- url     : https://prove2.me/submissions/83bf64a5-d937-45aa-884b-15f5e2496417

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
import Theorems.hex_77.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_ringHom_aeval_1cf643aaa8ce
import Theorems.hex_3b.hex_54.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_ratio_of_homog_457edb7b0a45
import Theorems.hex_35.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_mCoordIdeal_iff_1c5e13ad9b82
import Theorems.hex_7b.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_le_of_minimal_prime_over_coord_43e858181642
import Theorems.hex_e9.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_locLen_quot_eq_zero_c90823dae75d
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_98.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open VerticalPointSurjective
namespace GroundTheory.Heights₂.Heights
namespace VertPointSurj
theorem _root_.solution (hC : CurveCharts.Statement) (hSQ : SectionQuotLocal.Statement) :
    VertPointSurj.Statement := by
  classical
  intro T _ K' _ _ y s hP hs hsP m hm hlen
  obtain ⟨hfin, -, hch⟩ := hC T K' y hP
  obtain ⟨t, hyt, hrat⟩ := hch m hm
  have hrat' := hrat
  have : m.IsPrime := hm.isPrime

  have hunit : ∀ b : m.primeCompl, IsUnit ((curveRing y).subtype (b : curveRing y)) := by
    intro b
    refine isUnit_iff_ne_zero.mpr fun h => b.2 ?_
    have hb0 : (b : curveRing y) = 0 := Subtype.ext h
    rw [hb0]
    exact m.zero_mem
  let L := Localization.AtPrime m
  let ι : L →+* K' := IsLocalization.lift hunit
  have hinj0 : Function.Injective (algebraMap (curveRing y) L) :=
    IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors m)
  have hιinj : Function.Injective ι :=
    (IsLocalization.lift_injective_iff hunit).mpr fun c c' =>
      ⟨fun h => by rw [hinj0 h], fun h => by rw [Subtype.val_injective h]⟩
  have hιB : ∀ c : curveRing y, ι (algebraMap _ L c) = c := fun c => IsLocalization.lift_eq hunit c
  have hιmk : ∀ (a : curveRing y) (b : m.primeCompl) (v : K'),
      ι (IsLocalization.mk' L a b) = v ↔ (a : K') = ((b : curveRing y) : K') * v :=
    fun a b v => IsLocalization.lift_mk'_spec hunit a v b

  choose α β hβ hαβ using hrat
  let ρ : (Σ _ : Unit, T) → L := fun p => IsLocalization.mk' L (α p.2) (⟨β p.2, hβ p.2⟩ : m.primeCompl)
  have hιρ : ∀ p, ι (ρ p) = y p / y ⟨(), t⟩ := by
    rintro ⟨⟨⟩, u⟩
    exact (hιmk _ _ _).mpr (hαβ u).symm
  have hιev : ∀ {g : MRing (fun _ : Unit => T)} {d : ℕ}, IsMultiHomog g (fun _ => d) →
      ι (aeval ρ g) = aeval y g / y ⟨(), t⟩ ^ d := by
    intro g d hg
    rw [ringHom_aeval ι ρ g, show (fun p => ι (ρ p)) = fun p => y p / y ⟨(), t⟩ from funext hιρ]
    exact aeval_ratio_of_homog y t hg
  have hevB : ∀ {g : MRing (fun _ : Unit => T)} {d : ℕ} (c : curveRing y),
      IsMultiHomog g (fun _ => d) → aeval y g = (c : K') * y ⟨(), t⟩ ^ d →
        aeval ρ g = algebraMap _ L c := by
    intro g d c hg hgc
    apply hιinj
    rw [hιev hg, hιB, hgc, mul_div_assoc, div_self (pow_ne_zero _ hyt), mul_one]

  let r : (Σ _ : Unit, T) → IsLocalRing.ResidueField L := fun p => IsLocalRing.residue L (ρ p)
  have hWform : ∀ {g : MRing (fun _ : Unit => T)} {d : ℕ}, IsMultiHomog g (fun _ => d) →
      (g ∈ mCoordIdeal r ↔ aeval ρ g ∈ IsLocalRing.maximalIdeal L) := by
    intro g d hg
    rw [mem_mCoordIdeal_iff r hg, ← IsLocalRing.residue_eq_zero_iff, ringHom_aeval]
  have hWB : ∀ {g : MRing (fun _ : Unit => T)} {d : ℕ} (c : curveRing y),
      IsMultiHomog g (fun _ => d) → aeval y g = (c : K') * y ⟨(), t⟩ ^ d →
        (g ∈ mCoordIdeal r ↔ c ∈ m) := by
    intro g d c hg hgc
    rw [hWform hg, hevB c hg hgc]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff L m c
  have hXt : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ∉ mCoordIdeal r := by
    rw [hWB 1 (homogXt t) (by simp)]
    exact fun h => hm.ne_top ((Ideal.eq_top_iff_one m).mpr h)
  have hWprime : (mCoordIdeal r).IsPrime := RingHom.ker_isPrime _
  have hPW : mCoordIdeal y ≤ mCoordIdeal r := by
    obtain ⟨S, hS, hPS⟩ := CoordinateConeArithVar.isMultiHomogIdeal y
    intro f hfP
    rw [hPS] at hfP
    refine (Ideal.span_le.mpr ?_) hfP
    intro f hf
    obtain ⟨a, ha⟩ := hS f hf
    have ha' : IsMultiHomog f (fun _ => a ()) :=
      HilbertSamuel.SectionBounded.homog_congr ha fun k => by cases k; rfl
    have hfP' : f ∈ mCoordIdeal y := by rw [hPS]; exact Ideal.subset_span hf
    have hf0 : aeval y f = ((0 : curveRing y) : K') * y ⟨(), t⟩ ^ a () := by
      rw [(mem_mCoordIdeal_iff y ha').mp hfP']
      simp
    exact (hWB 0 ha' hf0).mpr m.zero_mem

  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective m.primeCompl (aeval ρ s)
  dsimp only at hab
  have hbx : ((b : curveRing y) : K') * aeval y s = (a : K') * y ⟨(), t⟩ := by
    have h1 := hιev (d := 1) hs
    rw [← hab, pow_one] at h1
    rw [(hιmk a b _).mp h1]
    field_simp
  have hlenA : locLen m (curveRing y ⧸ Ideal.span {a}) ≠ 0 := by
    rwa [← hSQ T K' y s hP hs hsP m t hm.isPrime hrat' a b b.2 hbx]
  have ham : a ∈ m := by
    by_contra h
    exact hlenA (locLen_quot_eq_zero m h)
  have hsW : s ∈ mCoordIdeal r := by
    rw [hWform hs, ← hab]
    exact (IsLocalization.AtPrime.mk'_mem_maximal_iff L m a b).mpr ham
  have hJW : mCoordIdeal y ⊔ Ideal.span {s} ≤ mCoordIdeal r :=
    sup_le hPW ((Ideal.span_singleton_le_iff_mem _).mpr hsW)

  have hcurve : curvePtIdeal y (mCoordIdeal r) = m := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro c ⟨d, g, h, hg, hh, hgW, hhW, hc⟩
      have hg' : IsMultiHomog g (fun _ => d ()) :=
        HilbertSamuel.SectionBounded.homog_congr hg fun k => by cases k; rfl
      have hh' : IsMultiHomog h (fun _ => d ()) :=
        HilbertSamuel.SectionBounded.homog_congr hh fun k => by cases k; rfl
      have heq : algebraMap _ L c * aeval ρ h = aeval ρ g := by
        apply hιinj
        rw [map_mul, hιB, hιev hh', hιev hg', ← hc, mul_div_assoc]
      have hmem : algebraMap _ L c * aeval ρ h ∈ IsLocalRing.maximalIdeal L := by
        rw [heq]
        exact (hWform hg').mp hgW
      rcases (IsLocalRing.maximalIdeal.isMaximal L).isPrime.mem_or_mem hmem with h1 | h1
      · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L m c).mp h1
      · exact absurd ((hWform hh').mpr h1) hhW
    · intro c hc
      obtain ⟨e, g, hg, hgc⟩ := exists_form y t hyt c
      have hgW : g ∈ mCoordIdeal r := (hWB c hg hgc).mpr hc
      have hXW : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ^ e ∉ mCoordIdeal r :=
        fun h => hXt (hWprime.mem_of_pow_mem _ h)
      have hval : (c : K') * aeval y ((X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ^ e) = aeval y g := by
        rw [map_pow, aeval_X, hgc]
      have key : ∀ h : MRing (fun _ : Unit => T), IsMultiHomog h (fun _ => e) → h ∉ mCoordIdeal r →
          (c : K') * aeval y h = aeval y g →
          c ∈ {b : curveRing y | ∃ (d : Unit → ℕ) (g h : MRing (fun _ : Unit => T)),
            IsMultiHomog g d ∧ IsMultiHomog h d ∧ g ∈ mCoordIdeal r ∧ h ∉ mCoordIdeal r ∧
              (b : K') * aeval y h = aeval y g} :=
        fun h hh hhW hv => ⟨fun _ => e, g, h, hg, hh, hgW, hhW, hv⟩
      exact Ideal.subset_span (key _ (homogXtPow t e) hXW hval)
  have ha0 : a ≠ 0 := by
    intro h0
    have hx0 : aeval y s ≠ 0 := fun h => hsP ((mem_mCoordIdeal_iff y hs).mpr h)
    have hb0 : ((b : curveRing y) : K') ≠ 0 := by
      intro h
      apply b.2
      rw [show (b : curveRing y) = 0 from Subtype.ext h]
      exact m.zero_mem
    have h2 := hbx
    rw [h0, ZeroMemClass.coe_zero, zero_mul] at h2
    exact mul_ne_zero hb0 hx0 h2
  have hWfrac : ∀ {f : MRing (fun _ : Unit => T)} {n : ℕ}, IsMultiHomog f (fun _ => n) →
      f ∈ mCoordIdeal r → ∃ a' b' : curveRing y, a' ∈ m ∧ b' ∉ m ∧
        ((b' : curveRing y) : K') * aeval y f = (a' : K') * y ⟨(), t⟩ ^ n := by
    intro f n hf hfW
    obtain ⟨⟨a', b'⟩, hab'⟩ := IsLocalization.mk'_surjective m.primeCompl (aeval ρ f)
    dsimp only at hab'
    refine ⟨a', b', ?_, b'.2, ?_⟩
    · have h1 := (hWform hf).mp hfW
      rw [← hab'] at h1
      exact (IsLocalization.AtPrime.mk'_mem_maximal_iff L m a' b').mp h1
    · have h1 := hιev hf
      rw [← hab'] at h1
      rw [(hιmk a' b' _).mp h1]
      field_simp

  have hmin : ∀ Q : Ideal (MRing (fun _ : Unit => T)), Q.IsPrime → mCoordIdeal y ⊔ Ideal.span {s} ≤ Q →
      Q ≤ mCoordIdeal r → mCoordIdeal r ≤ Q := by
    intro Q hQ hJQ hQW
    have hPQ : mCoordIdeal y ≤ Q := le_trans le_sup_left hJQ
    have hsQ : s ∈ Q := hJQ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
    exact le_of_minimal_prime_over_coord y t hyt hfin m hm (mCoordIdeal r) Q hQ hPQ hQW hXt hWB hWfrac
      (CoordinateConeArithVar.isMultiHomogIdeal r) ha0 hs hsQ hbx
  have hmp : mCoordIdeal r ∈ (mCoordIdeal y ⊔ Ideal.span {s}).minimalPrimes :=
    ⟨⟨hWprime, hJW⟩, fun Q hQ hQW => hmin Q hQ.1 hQ.2 hQW⟩
  have hD : mCoordIdeal r ∈ divSupp (mCoordIdeal y) s := by
    rw [divSupp, Set.mem_ofPred_eq]
    exact ⟨hmp, fun _ => ⟨t, hXt⟩⟩
  exact ⟨mCoordIdeal r, hD, hcurve⟩
end VertPointSurj
end GroundTheory.Heights₂.Heights
