-- Prove2me | solution 1 for GlobalTheory.BKReal.SepFil.dvd_of_forall_near_OD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:26:34.826308+00:00
-- url     : https://prove2.me/submissions/9555550b-a853-4ee1-9953-3d7d3e8c7168

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CrisToODToOCr
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_ca.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApprox
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_ff.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElementStatement
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_d8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdOfForallNearOD
import Theorems.hex_8b.hex_21.Thm_GlobalTheory_BKReal_SepFil_dvd_of_forall_near
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_13.hex_5e.Thm_GlobalTheory_BKReal_PiSys_span_ev_eis
import Theorems.hex_d6.hex_f8.Thm_GlobalTheory_Decompl_crd_map
import Theorems.hex_0c.hex_5c.Thm_GlobalTheory_Decompl_crd_mul
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_Decompl_crd_natCast_mul
import Theorems.hex_83.hex_30.Thm_GlobalTheory_Decompl_crd_sum
import Theorems.hex_4e.hex_ce.Thm_GlobalTheory_Decompl_ext_crd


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
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.SepFil
namespace GlobalTheory.BKReal.SepFil
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (e : ℕ) [NeZero e] (O K : Type) [CommRing O]
    [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K]
    [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (ϖ : PiSys l e) (m : ℕ) (w : OD l O),
    (∀ k : ℕ, ∃ y : OA l O, ϖ.iAl O K (EIn l e _) ^ m ∣ w - (l : OD l O) ^ k * toOD l O y) →
    ϖ.iAl O K (EIn l e _) ^ m ∣ w := by
  intro l _ e _ O K _ _ _ _ _ _ _ _ _ ϖ m w h
  have hE : ϖ.iAl O K (EIn l e _) = 1 ⊗ₜ ainfToBdRp l (ϖ.ev 1 (eis l 1 e)) :=
    (ϖ.iAl_of_mem O K (E_mem l e _) _).trans (congrArg (toOD l O) (ϖ.iA_E 1 O K))
  set d := ϖ.ev 1 (eis l 1 e) with hd_def
  have hd : Ideal.span {d} = RingHom.ker (Per.θ l) := ϖ.span_ev_eis 1
  have hξ : ϖ.iAl O K (EIn l e _) ^ m = (1 : O) ⊗ₜ[ℤ_[l]] (GlobalTheory.MemLoc.aDp l d ^ m) := by
    rw [hE, Algebra.TensorProduct.tmul_pow, one_pow]
    rfl
  rw [hξ] at h ⊢
  let b := Module.Free.chooseBasis ℤ_[l] O
  have key : ∀ i, GlobalTheory.MemLoc.aDp l d ^ m ∣ GlobalTheory.Decompl.crd b i w := by
    intro i
    refine dvd_of_forall_near hd m _ fun r ↦ ?_
    obtain ⟨y, z, hz⟩ := h r
    refine ⟨GlobalTheory.Decompl.crd b i y, GlobalTheory.Decompl.crd b i z, ?_⟩
    have h1 := congrArg (GlobalTheory.Decompl.crd b i) hz
    have h2 : GlobalTheory.Decompl.crd b i (toOD l O y) = GlobalTheory.MemLoc.aDp l (GlobalTheory.Decompl.crd b i y) :=
      GlobalTheory.Decompl.crd_map b (ainfToBdRp l) i y
    rw [LinearMap.map_sub, ← Nat.cast_pow, GlobalTheory.Decompl.crd_natCast_mul, GlobalTheory.Decompl.crd_mul, h2,
      Nat.cast_pow] at h1
    exact h1
  choose c hc using key
  refine ⟨∑ j, b j ⊗ₜ[ℤ_[l]] c j, GlobalTheory.Decompl.ext_crd b fun i ↦ ?_⟩
  rw [GlobalTheory.Decompl.crd_mul, GlobalTheory.Decompl.crd_sum, ← hc i]
end GlobalTheory.BKReal.SepFil
