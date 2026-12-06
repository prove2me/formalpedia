-- Prove2me | solution 1 for GlobalTheory.NormOneUnit.resChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:45:23.35+00:00
-- url     : https://prove2.me/submissions/25574f23-bda2-4c4d-b6e8-68779f0aa353

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_a8.hex_98.Thm_GlobalTheory_NormOneUnit_val_eq_one
import Theorems.hex_a1.hex_88.Thm_GlobalTheory_NormOneUnit_value_of_congr
import Theorems.hex_17.hex_b4.Thm_GlobalTheory_NormOneUnit_exists_isResChar
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_d9.hex_db.Thm_GlobalTheory_IdealTransport_mem_one_iff
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_e5.hex_e4.Thm_GlobalTheory_Mem_Col2_afIso_tmul_one
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_21.hex_26.Thm_GlobalTheory_Mem_ReadTwist_finAf_mem_intU_iff
import Theorems.hex_fa.hex_03.Thm_GlobalTheory_Mem_ReadTwist_local_mem_suppAt
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_Mem_ReadTwist_local_mem_unitIdl
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
namespace GlobalTheory.NormOneUnit
theorem _root_.solution (h : Reads σ μ ξ) (ht : ∀ P, ξ.TameAt P) (P : HeightOneSpectrum (𝓞 E)) (a : (𝓞 E ⧸ P.asIdeal)ˣ)
    (b : 𝓞 E) (x : Eˣ) (hx : (x : E) = b) (hb : Ideal.Quotient.mk P.asIdeal b = a) :
    σ ((resChar μ P a : Kˣ) : K) = ((ξ.locK P x : ℂˣ) : ℂ) := by
  classical
  have p1 : ∀ c : 𝓞 E, ((toRInt F E c : RInt F E) : AfE F E) = ((c : E) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) := by
    intro c
    rfl
  have p2 : ∀ (y : E) (Q : HeightOneSpectrum (𝓞 E)), afIso F E (y ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) Q = algebraMap E (Q.adicCompletion E) y := by
    intro y Q
    rw [afIso_tmul_one]
    rfl
  have p3 : ∀ (z : (P.adicCompletion E)ˣ), afIso F E (finAf F E (Neutral.B1.localIdele E P z) : AfE F E) P = z := by
    intro z
    rw [afIso_finAf]
    exact Pi.mulSingle_eq_same (M := fun Q : HeightOneSpectrum (𝓞 E) => Q.adicCompletion E) P (z : P.adicCompletion E)
  have p4 : ∀ (z : (P.adicCompletion E)ˣ) (Q : HeightOneSpectrum (𝓞 E)), Q ≠ P → afIso F E (finAf F E (Neutral.B1.localIdele E P z) : AfE F E) Q = 1 := by
    intro z Q hQ
    rw [afIso_finAf]
    exact Pi.mulSingle_eq_of_ne (M := fun Q : HeightOneSpectrum (𝓞 E) => Q.adicCompletion E) hQ (z : P.adicCompletion E)

  have hM : ∀ (Q : HeightOneSpectrum (𝓞 E)) (z : RInt F E), afIso F E (z : AfE F E) Q = 0 → z ∈ Q.asIdeal.map (toRInt F E) := by
    intro Q z hz
    have hQ0 : (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) ≠ 0 := by
      rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
      exact Q.ne_bot
    have hone : (1 : E) ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹ := by
      rw [FractionalIdeal.coe_ideal_mul_inv Q.asIdeal Q.ne_bot]
      exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩

    have hval : ∀ q ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹, ∀ Q' : HeightOneSpectrum (𝓞 E), Q' ≠ Q →
        Q'.valuation E q ≤ 1 := by
      intro q hq Q' hQ'
      have hnle : ¬ Q.asIdeal ≤ Q'.asIdeal := by
        intro hle
        apply hQ'
        exact HeightOneSpectrum.ext ((Q.isMaximal.eq_of_le Q'.isPrime.ne_top hle).symm)
      obtain ⟨y, hyQ, hyQ'⟩ := Set.not_subset.mp hnle
      have hqy := (FractionalIdeal.mem_inv_iff hQ0).mp hq (algebraMap (𝓞 E) E y) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y, hyQ, rfl⟩)
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp hqy
      have h1 : Q'.valuation E (q * algebraMap (𝓞 E) E y) ≤ 1 := by
        rw [← hr]
        exact HeightOneSpectrum.valuation_le_one Q' r
      have h2 : Q'.valuation E (algebraMap (𝓞 E) E y) = 1 := val_eq_one hyQ'
      rw [map_mul, h2, mul_one] at h1
      exact h1
    have hint : ∀ q ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹,
        (q ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * (z : AfE F E) ∈ RInt F E := by
      intro q hq
      rw [mem_rInt_iff]
      intro Q'
      have hmul : afIso F E ((q ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * (z : AfE F E)) Q' =
          afIso F E (q ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) Q' * afIso F E (z : AfE F E) Q' := by
        rw [map_mul]
        rfl
      rw [hmul, p2, map_mul]
      by_cases hQ' : Q' = Q
      · subst hQ'
        rw [hz, map_zero, mul_zero]
        exact zero_le
      · have hz1 := (mem_rInt_iff F E (z : AfE F E)).mp z.2 Q'
        have hc : Valued.v ((algebraMap E (Q'.adicCompletion E)) q) = Q'.valuation E q :=
          IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) Q' q
        rw [hc]
        exact mul_le_one' (hval q hq Q' hQ') hz1
    have key : ∀ t ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹,
        ∃ w ∈ Q.asIdeal.map (toRInt F E), (w : AfE F E) = (t ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * (z : AfE F E) := by
      intro t ht'
      refine FractionalIdeal.mul_induction_on ht' ?_ ?_
      · intro i hi j hj
        obtain ⟨i', hi', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hi
        refine ⟨toRInt F E i' * ⟨_, hint j hj⟩, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hi'), ?_⟩
        rw [Subring.coe_mul, p1, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      · rintro x y ⟨w1, hw1, e1⟩ ⟨w2, hw2, e2⟩
        refine ⟨w1 + w2, Ideal.add_mem _ hw1 hw2, ?_⟩
        rw [Subring.coe_add, e1, e2, TensorProduct.add_tmul, add_mul]
    obtain ⟨w, hw, ew⟩ := key 1 hone
    have hwz : w = z := by
      apply Subtype.ext
      rw [ew, ← Algebra.TensorProduct.one_def, one_mul]
    exact hwz ▸ hw
  have hbP : b ∉ P.asIdeal := by
    intro hmem
    have h0 : Ideal.Quotient.mk P.asIdeal b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact a.ne_zero (hb ▸ h0)
  have hux : Formalism.L2.Host.IsUnitAt P (atFin P x) := by
    show Valued.v (algebraMap E (P.adicCompletion E) (x : E)) = 1
    have hc : Valued.v ((algebraMap E (P.adicCompletion E)) (x : E)) = P.valuation E (x : E) :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) P (x : E)
    rw [hc, hx]
    exact val_eq_one hbP
  have hyU : finAf F E (Neutral.B1.localIdele E P (atFin P x)) ∈ intU F E :=
    (GlobalTheory.Mem.ReadTwist.finAf_mem_intU_iff _).mpr (GlobalTheory.Mem.ReadTwist.local_mem_unitIdl hux)
  let u : (RInt F E)ˣ := Submonoid.unitsEquivUnitsType _ ⟨_, hyU⟩
  have hu : ((u : RInt F E) : AfE F E) = (finAf F E (Neutral.B1.localIdele E P (atFin P x)) : AfE F E) := rfl
  have hs : Units.map (RInt F E).subtype.toMonoidHom u ∈ suppAt E (P.under (𝓞 F)) :=
    GlobalTheory.Mem.ReadTwist.local_mem_suppAt P _
  have hA : (u : RInt F E) - toRInt F E b ∈ P.asIdeal.map (toRInt F E) := by
    apply hM
    rw [AddSubgroupClass.coe_sub, map_sub, hu, p1]
    show afIso F E _ P - afIso F E _ P = 0
    rw [p3, p2]
    show algebraMap E (P.adicCompletion E) (x : E) - _ = 0
    rw [hx, sub_self]
  have hB : ∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → (u : RInt F E) - 1 ∈ Q.asIdeal.map (toRInt F E) := by
    intro Q hQ
    apply hM
    rw [AddSubgroupClass.coe_sub, map_sub, hu, OneMemClass.coe_one, map_one]
    show afIso F E _ Q - 1 = 0
    rw [p4 _ Q hQ, sub_self]
  have hex := exists_isResChar h ht P
  have hIs := hex.choose_spec (P.under (𝓞 F)) rfl u a b hb hs hA hB
  have hv := (value_of_congr h ht (u := Units.map (RInt F E).subtype.toMonoidHom u) (y := (u : RInt F E)) rfl hbP hx hA hB).2
  rw [Formalism.L2.DIV.resChar, dif_pos hex, ← hIs]
  exact hv
end GlobalTheory.NormOneUnit
