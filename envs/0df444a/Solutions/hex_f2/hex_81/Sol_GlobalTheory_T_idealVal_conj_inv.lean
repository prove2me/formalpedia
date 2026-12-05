-- Prove2me | solution 1 for GlobalTheory.T.idealVal_conj_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:29:44.996163+00:00
-- url     : https://prove2.me/submissions/e39493a7-cc57-4ad2-be36-721167dccc24

import Mathlib
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompat
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompatStatement
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_0b.hex_23.Thm_GlobalTheory_AdeleBaseChange_locMap_algebraMap
import Theorems.hex_4f.hex_e0.Thm_GlobalTheory_CuspRep_conjFin_algebraMap
import Theorems.hex_2d.hex_f3.Thm_GlobalTheory_CuspRep_eq_conjSrc
import Theorems.hex_ce.hex_44.Thm_GlobalTheory_CuspRep_pLoc_conjFin
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Doubling_algebraMap_norm_eq
import Theorems.hex_a6.hex_b2.Thm_GlobalTheory_LFun_InertChart_continuous_complMap
import Theorems.hex_9a.hex_fc.Thm_GlobalTheory_LFun_SplitVal_sigR_extZero
import Theorems.hex_af.hex_1a.Thm_GlobalTheory_LFun_UnrAt_locChar_eq_val
import Theorems.hex_b2.hex_d8.Thm_GlobalTheory_LFun_coe_locIdele
import Theorems.hex_24.hex_66.Thm_GlobalTheory_LFun_finSingle_ne
import Theorems.hex_1f.hex_7f.Thm_GlobalTheory_LFun_finSingle_self
import Theorems.hex_a3.hex_b4.Thm_GlobalTheory_Mem_Chr_conjPl_symm_iff
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_61.hex_7b.Thm_GlobalTheory_Mem_Chr_exists_finCompl_map
import Theorems.hex_f5.hex_b8.Thm_GlobalTheory_UnrEuler_ConjVal_count_conjI
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
section Conj
open GlobalTheory.Mem.Chr
omit [IsTotallyComplex E]
end Conj
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
section Conj
open GlobalTheory.Mem.Chr
omit [IsTotallyComplex E]
end Conj
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
section Conj
open GlobalTheory.Mem.Chr
omit [IsTotallyComplex E]
end Conj
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Base
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "AF" => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F
end Base
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Base
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "AF" => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F
end Base
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Compl
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
end Compl
end GlobalTheory.LFun
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Base
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "AF" => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F
end Base
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Characters
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif)
end Characters
end GlobalTheory.LFun
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Base
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "AF" => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F
end Base
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
namespace GlobalTheory.UnrEuler.ConjVal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors TensorProduct
open Formalism.L2.Host (aboveF)
open GlobalTheory.CuspRep (conjSrc conjLoc conjFin conjLoc_spec conjPl_conjSrc conjSrc_injective)
open GlobalTheory.Mem.Chr (ConjPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem sigR_locIdele {σ : E →ₐ[F] E} {c : E ≃+* E} (hc : ∀ x, σ x = c x) (w : HeightOneSpectrum (𝓞 E))
    (x : ((conjSrc c w).adicCompletion E)ˣ) :
    sigR (AF F) σ (locIdele F (conjSrc c w) x : AF F ⊗[F] E) =
      locIdele F w (Units.map (conjLoc c w).toMonoidHom x) := by
  classical
  rw [coe_locIdele, coe_locIdele, RingHom.map_add, RingHom.map_sub, RingHom.map_one, SplitVal.sigR_extZero,
    SplitVal.sigR_extZero, RingHom.map_one]
  congr 2
  rw [RingEquiv.eq_symm_apply, GlobalTheory.DefU.ClassFin.finAdEquiv_sigR σ c hc, RingEquiv.apply_symm_apply]
  refine FiniteAdeleRing.ext _ fun u => ?_
  change conjLoc c u (Neutral.B1.finiteSingle E (conjSrc c w) x (conjSrc c u)) = _
  by_cases e : u = w
  · subst e
    rw [finSingle_self, finSingle_self]
    rfl
  · rw [finSingle_ne e, finSingle_ne ((conjSrc_injective c).ne e), map_one]
end GlobalTheory.UnrEuler.ConjVal
end
end
section
noncomputable section
namespace GlobalTheory.UnrEuler.ConjVal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors TensorProduct
open Formalism.L2.Host (aboveF)
open GlobalTheory.CuspRep (conjSrc conjLoc conjFin conjLoc_spec conjPl_conjSrc conjSrc_injective)
open GlobalTheory.Mem.Chr (ConjPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem locChar_conjLoc {σ : E →ₐ[F] E} (hE : IsCMExt F E σ) {c : E ≃+* E} (hc : ∀ x, σ x = c x) {ν : Chr F E}
    (hν : ∀ x : (AF F)ˣ, ν (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) x) = 1)
    (w : HeightOneSpectrum (𝓞 E)) (x : ((conjSrc c w).adicCompletion E)ˣ) :
    locChar ν w (Units.map (conjLoc c w).toMonoidHom x) = (locChar ν (conjSrc c w) x)⁻¹ := by
  have e : Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E)
      (Units.map (Algebra.norm (AF F) : AF F ⊗[F] E →* AF F) (locIdele F (conjSrc c w) x)) =
      locIdele F (conjSrc c w) x * locIdele F w (Units.map (conjLoc c w).toMonoidHom x) :=
    Units.ext (by
      rw [Units.val_mul, ← sigR_locIdele hc]
      exact GlobalTheory.Doubling.algebraMap_norm_eq hE _)
  have k := hν (Units.map (Algebra.norm (AF F) : AF F ⊗[F] E →* AF F) (locIdele F (conjSrc c w) x))
  rw [e, map_mul] at k
  refine eq_inv_of_mul_eq_one_right ?_
  exact (map_mul Circle.toUnits _ _).symm.trans ((congrArg Circle.toUnits k).trans (map_one _))
end GlobalTheory.UnrEuler.ConjVal
end
end
section
noncomputable section
namespace GlobalTheory.UnrEuler.ConjVal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors TensorProduct
open Formalism.L2.Host (aboveF)
open GlobalTheory.CuspRep (conjSrc conjLoc conjFin conjLoc_spec conjPl_conjSrc conjSrc_injective)
open GlobalTheory.Mem.Chr (ConjPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem val_eq_inv {σ : E →ₐ[F] E} (hE : IsCMExt F E σ) {c : E ≃+* E} (hc : ∀ x, σ x = c x) {ν : Chr F E}
    (hν : ∀ x : (AF F)ˣ, ν (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) x) = 1)
    {w : HeightOneSpectrum (𝓞 E)} (hw : UnrAt ν w) : val ν w = (val ν (conjSrc c w))⁻¹ := by
  have h1 := Formalism.L2.Host.unif_spec (conjSrc c w)
  have h3 : val ν (conjSrc c w) = locChar ν (conjSrc c w) (Formalism.L2.Host.atFin _ (Formalism.L2.Host.unif (conjSrc c w))) := rfl
  rw [h3]
  generalize Formalism.L2.Host.atFin _ (Formalism.L2.Host.unif (conjSrc c w)) = x at h1
  have h4 : Formalism.L2.Host.IsUnifAt w (Units.map (conjLoc c w).toMonoidHom x) :=
    ((conjLoc_spec c w).2.2 x).trans h1
  rw [← hw.locChar_eq_val h4, locChar_conjLoc hE hc hν]
end GlobalTheory.UnrEuler.ConjVal
end
end
section
noncomputable section
namespace GlobalTheory.UnrEuler.ConjVal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors TensorProduct
open Formalism.L2.Host (aboveF)
open GlobalTheory.CuspRep (conjSrc conjLoc conjFin conjLoc_spec conjPl_conjSrc conjSrc_injective)
open GlobalTheory.Mem.Chr (ConjPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem idealVal_conjI : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ ν : Chr F E, (∀ x : (AF F)ˣ, ν (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) x) = 1) → ∀ 𝔠 : FractionalIdeal (𝓞 E)⁰ E, 𝔠 ≠ 0 → (∀ w : HeightOneSpectrum (𝓞 E), FractionalIdeal.count E w 𝔠 ≠ 0 → UnrAt ν w) → idealVal ν (conjI σ 𝔠) = (idealVal ν 𝔠)⁻¹ := by
  intro F E _ _ _ _ _ σ hE ν hν 𝔠 h0 hu
  have hσ : ∀ x, σ (σ x) = x := fun x => by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply τ.injective
    rw [hE.2.2.2, hE.2.2.2, star_star]
  let c : E ≃+* E := RingEquiv.ofBijective (σ : E →+* E) (Function.Involutive.bijective hσ)
  have hc : ∀ x, σ x = c x := fun _ => rfl
  have hinv : Function.Involutive (conjSrc c) := fun w => by
    refine (GlobalTheory.CuspRep.eq_conjSrc fun x => ?_).symm
    rw [← conjPl_conjSrc c w, ← hc, ← hc, hσ]
  unfold idealVal
  rw [← finprod_inv_distrib, ← finprod_comp_equiv (hinv.toPerm _)]
  refine finprod_congr fun w => ?_
  change val ν (conjSrc c w) ^ FractionalIdeal.count E (conjSrc c w) (conjI σ 𝔠) = _
  have h1 := conjPl_conjSrc c (conjSrc c w)
  rw [hinv w] at h1
  rw [count_conjI hc h1 h0]
  by_cases hw : FractionalIdeal.count E w 𝔠 = 0
  · simp [hw]
  rw [val_eq_inv hE hc hν (hu w hw), inv_zpow, inv_inv]
end GlobalTheory.UnrEuler.ConjVal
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
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
set_option maxHeartbeats 1000000
theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ ν : Chr F E, (∀ x : (AF F)ˣ, ν (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) x) = 1) → ∀ 𝔠 : FractionalIdeal (𝓞 E)⁰ E, 𝔠 ≠ 0 → (∀ w : HeightOneSpectrum (𝓞 E), FractionalIdeal.count E w 𝔠 ≠ 0 → UnrAt ν w) → idealVal ν (conjI σ 𝔠) = (idealVal ν 𝔠)⁻¹ := by
  first | exact @GlobalTheory.UnrEuler.ConjVal.idealVal_conjI | exact GlobalTheory.UnrEuler.ConjVal.idealVal_conjI | (intros; apply GlobalTheory.UnrEuler.ConjVal.idealVal_conjI <;> assumption)
