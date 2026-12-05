-- Prove2me | solution 1 for GlobalTheory.SeeConjZMod.exists_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:06:41.271148+00:00
-- url     : https://prove2.me/submissions/195dc7e4-b436-4247-9500-a5057c1584a9

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_a0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DivisibilityTypeProductReadLevelPlaces
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_4a.hex_f7.Thm_GlobalTheory_SeeConjZMod_dvd_of_mem_primes
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Res
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {E}
variable {F}
private theorem portHelper9590460499fc (I : Ideal (𝓞 E)) (h : I ≠ ⊥) : Function.Surjective (cmpS F I) := by
  classical
  set π : intAf F E →+* intAf F E ⧸ idS F I := Ideal.Quotient.mk (idS F I) with hπ
  set T : Subring (intAf F E) := ((π.comp (oToS F E)).range).comap π with hT
  have hO : ∀ b : 𝓞 E, oToS F E b ∈ T := fun b => ⟨b, rfl⟩
  have hN : ((Ideal.absNorm I : ℕ) : intAf F E) ∈ idS F I := by
    have : oToS F E ((Ideal.absNorm I : ℕ) : 𝓞 E) ∈ idS F I := Ideal.mem_map_of_mem _ (Ideal.absNorm_mem I)
    simpa using this
  have hD : ((Ideal.absNorm I : ℕ) : 𝓞 F) ≠ 0 := by
    have : Ideal.absNorm I ≠ 0 := fun h0 => h (Ideal.absNorm_eq_zero_iff.1 h0)
    exact_mod_cast this
  have hle : intAf F E ≤ T.map (intAf F E).subtype := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨b, rfl⟩ | ⟨y, rfl⟩)
    · obtain ⟨b0, hb0⟩ := b.2
      refine ⟨oToS F E b0, hO b0, ?_⟩
      show (algebraMap (𝓞 E) E b0) ⊗ₜ[F] (1 : Af F) = _
      rw [hb0]
    · obtain ⟨r, y', hy', e⟩ := Formalism.UG.P.integral_adele_approximation_holds F _ hD (y : Af F) y.2
      have hy1 : (1 : E) ⊗ₜ[F] (y' : Af F) ∈ intAf F E :=
        Subring.subset_closure (Or.inr ⟨⟨y', hy'⟩, rfl⟩)
      refine ⟨oToS F E (algebraMap (𝓞 F) (𝓞 E) r) + ((Ideal.absNorm I : ℕ) : intAf F E) * ⟨_, hy1⟩, ?_, ?_⟩
      · refine T.add_mem (hO _) ?_
        have h0 : π (((Ideal.absNorm I : ℕ) : intAf F E) * ⟨_, hy1⟩) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ hN)
        rw [hT, Subring.mem_comap, h0]
        exact Subring.zero_mem _
      · show (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) r)) ⊗ₜ[F] (1 : Af F) +
          (((Ideal.absNorm I : ℕ) : intAf F E) : E ⊗[F] Af F) * ((1 : E) ⊗ₜ[F] (y' : Af F)) = (1 : E) ⊗ₜ[F] (y : Af F)
        have h1 : algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) r) = algebraMap F E (algebraMap (𝓞 F) F r) := by
          rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
        have h2 : (algebraMap F E (algebraMap (𝓞 F) F r)) ⊗ₜ[F] (1 : Af F) =
            (1 : E) ⊗ₜ[F] (algebraMap (𝓞 F) (Af F) r) := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
            ← IsScalarTower.algebraMap_apply]
        have h3 : (((Ideal.absNorm I : ℕ) : intAf F E) : E ⊗[F] Af F) =
            (1 : E) ⊗ₜ[F] (algebraMap (𝓞 F) (Af F) ((Ideal.absNorm I : ℕ) : 𝓞 F)) := by
          rw [map_natCast]
          have : ((1 : E) ⊗ₜ[F] ((Ideal.absNorm I : ℕ) : Af F) : E ⊗[F] Af F) =
              (Algebra.TensorProduct.includeRight : Af F →ₐ[F] E ⊗[F] Af F) ((Ideal.absNorm I : ℕ) : Af F) := rfl
          rw [this, map_natCast]
          simp
        rw [h1, h2, h3, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_add, ← e]
  intro q
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨s', hs', e⟩ := hle s.2
  have : s' = s := Subtype.ext e
  subst this
  obtain ⟨b, hb⟩ := hs'
  exact ⟨Ideal.Quotient.mk I b, hb⟩
end Res
end Formalism.L2.DIV
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.SeeConjZMod

theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m : ℕ}
    (hm : m ≠ 0) (hsq : ∀ P : Pl E, ((m : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (s : Formalism.L2.Herm.intAf F E)
    (h : ∀ P : Pl E, ((m : ℕ) : 𝓞 E) ∈ P.asIdeal → resS F P s = 0) :
    ∃ t : Formalism.L2.Herm.intAf F E, s = (m : ℕ) * t := by
  have hm0 : ((m : ℕ) : 𝓞 E) ≠ 0 := by exact_mod_cast hm
  obtain ⟨q, hq⟩ := Formalism.L2.DIV.portHelper9590460499fc (F := F) (Ideal.span {((m : ℕ) : 𝓞 E)}) (by simpa using hm0)
    (Ideal.Quotient.mk _ s)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hb : oToS F E b - s ∈ idS F (Ideal.span {((m : ℕ) : 𝓞 E)}) :=
    Ideal.Quotient.eq.1 hq
  rw [idS, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at hb
  obtain ⟨u, hu⟩ := hb
  have hd : ((m : ℕ) : 𝓞 E) ∣ b := by
    refine dvd_of_mem_primes hm0 fun P hP => ⟨hsq P, ?_⟩
    have e := congrArg (resS F P) hu
    rw [map_sub, h P hP, sub_zero, resS_oToS, map_mul, map_natCast] at e
    have e0 : ((m : ℕ) : kP P) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hP
    rw [e0, zero_mul] at e
    exact Ideal.Quotient.eq_zero_iff_mem.1 e
  obtain ⟨w, rfl⟩ := hd
  refine ⟨oToS F E w - u, ?_⟩
  rw [map_mul, map_natCast] at hu
  linear_combination -hu
