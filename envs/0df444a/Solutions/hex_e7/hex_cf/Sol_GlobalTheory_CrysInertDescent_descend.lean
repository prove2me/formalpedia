-- Prove2me | solution 1 for GlobalTheory.CrysInertDescent.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:37:59.180044+00:00
-- url     : https://prove2.me/submissions/ba304e85-3c8a-4286-9a1c-5ed582e95d3d

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_f4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixesMaximalUnramifiedExtensionQlStatement
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePeriodsExtensionSpanStatement
import Definitions.hex_e6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInertiaMulGaloisCompositumStatement
import Definitions.hex_e5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpeiserDescentSpanStatement
import Definitions.hex_9f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfCrystallinePeriodsLeSpanStatement
import Definitions.hex_ac.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriods
import Theorems.hex_33.hex_57.Thm_GlobalTheory_CrysInertDescent_L_lift
import Theorems.hex_cc.hex_20.Thm_GlobalTheory_CrysInertDescent_L_speiser
import Theorems.hex_8b.hex_80.Thm_GlobalTheory_CrysInertDescent_sigQ_one
import Theorems.hex_0e.hex_9a.Thm_GlobalTheory_CrysInertDescent_sigQ_mul
import Theorems.hex_c1.hex_78.Thm_GlobalTheory_CrysInertDescent_sigQ_smul
import Theorems.hex_66.hex_c5.Thm_GlobalTheory_CrysInertDescent_mem_res
import Theorems.hex_b6.hex_61.Thm_GlobalTheory_CrysInertDescent_finite_range_restrictGaloisMaxUnramifiedSubfield
import Theorems.hex_14.hex_c4.Thm_GlobalTheory_CrysInertDescent_conj_mem
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.RegularRing
open GlobalTheory GlobalTheory.CrysInertDescent
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
namespace GlobalTheory.CrysInertDescent
theorem _root_.solution (P : LocPrime l) {LL : FinExt l} (T : QLat LL) (K' F K'' : FinExt l) (hN : (GK K').Normal)
    (hK'' : K''.1 = K'.1 ⊔ F.1)
    (hfix : ∀ i : Gl l, i ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) → (i : GQ l) ∈ GK F →
      ∀ w ∈ DcrisK₀ (P.PD K'') (T.ρ.comp (inclG K'')), sigQ P T i w = w) :
    ∀ m ∈ DcrisK₀ (P.PD K'') (T.ρ.comp (inclG K'')),
      m ∈ Submodule.span ↥(MaximalUnramifiedExtension l) (↑(DcrisK₀ (P.PD F) (T.ρ.comp (inclG F))) : Set (P.R.B ⊗[ℚ_[l]] T.V)) := by
  letI : Algebra ↥(K0 K'') ↥(MaximalUnramifiedExtension l) :=
    (IntermediateField.inclusion (inf_le_right : K0 K'' ≤ MaximalUnramifiedExtension l)).toRingHom.toAlgebra
  haveI : IsScalarTower ↥(K0 K'') ↥(MaximalUnramifiedExtension l) (P.R.B ⊗[ℚ_[l]] T.V) :=
    IsScalarTower.of_algebraMap_smul fun c w => by
      rw [← algebraMap_smul P.R.B c w, ← algebraMap_smul P.R.B (algebraMap ↥(K0 K'') ↥(MaximalUnramifiedExtension l) c) w]
      rfl
  haveI := (P.PD K'').finK₀
  intro m hm
  have key := L_speiser (G := ↥(GK F)) (L := ↥(K0 K'')) (Ω := ↥(MaximalUnramifiedExtension l)) (M := P.R.B ⊗[ℚ_[l]] T.V)
    (fun g c => ⟨(g : GQ l) c, kur_stable _ c.2⟩) (fun g => embeddingRestrictMaxUnramified K'' (g : GQ l))
    (fun g => (sigQ P T (inclG F g)).toAddMonoidHom) (DcrisK₀ (P.PD K'') (T.ρ.comp (inclG K'')))
    (fun g h c => rfl) (fun c => rfl)
    (fun w => by
      change sigQ P T (inclG F 1) w = w
      rw [map_one]
      exact sigQ_one P T w)
    (fun g h w => by
      change sigQ P T (inclG F (g * h)) w = sigQ P T (inclG F g) (sigQ P T (inclG F h) w)
      rw [map_mul, sigQ_mul]
      rfl)
    (fun g c w => by
      change sigQ P T (inclG F g) (c • w) = embeddingRestrictMaxUnramified K'' (g : GQ l) c • sigQ P T (inclG F g) w
      rw [← algebraMap_smul P.R.B c w, sigQ_smul, ← algebraMap_smul P.R.B (embeddingRestrictMaxUnramified K'' (g : GQ l) c)]
      congr 1
      exact P.actQ_Kur _ _ _ rfl)
    (finite_range_restrictGaloisMaxUnramifiedSubfield K'' F)
    (fun g w hw => by
      change sigQ P T (inclG F g) w ∈ _
      rw [mem_res] at hw ⊢
      intro k
      have hk' := conj_mem K' F K'' hN hK'' (g : GQ l) (k : GQ l) g.2 k.2
      let k' : Gl l := (inclG F g)⁻¹ * inclG K'' k * inclG F g
      have e1 : inclG K'' k * inclG F g = inclG F g * k' := by
        show _ = inclG F g * ((inclG F g)⁻¹ * inclG K'' k * inclG F g)
        group
      have e2 : sigQ P T k' w = w := hw ⟨_, hk'⟩
      rw [← LinearMap.comp_apply, ← sigQ_mul, e1, sigQ_mul, LinearMap.comp_apply, e2])
    (fun g hg w hw => by
      change sigQ P T (inclG F g) w = w
      have hfx : ∀ x ∈ K0 K'', (g : GQ l) x = x := fun x hx => congrArg Subtype.val (hg ⟨x, hx⟩)
      obtain ⟨i, hi, hiF, hih⟩ := L_lift l K' F K'' hN hK'' (g : GQ l) g.2 hfx
      let j : Gl l := i⁻¹ * inclG F g
      have e1 : inclG F g = i * j := (mul_inv_cancel_left i _).symm
      have e2 : sigQ P T j w = w := by
        rw [mem_res] at hw
        exact hw ⟨_, hih⟩
      rw [e1, sigQ_mul, LinearMap.comp_apply, e2]
      exact hfix i hi hiF w hw)
    m hm
  refine Submodule.span_mono ?_ key
  rintro w ⟨_, hinv⟩
  rw [SetLike.mem_coe, mem_res]
  exact hinv
end GlobalTheory.CrysInertDescent
