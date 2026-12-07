-- Prove2me | solution 1 for GlobalTheory.BKReal.OfCrystal.exists_iW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:10.937481+00:00
-- url     : https://prove2.me/submissions/8137be45-9eac-4143-ad9f-c5bb777a42b8

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O : Type} (K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
namespace GlobalTheory.BKReal.OfCrystal
theorem _root_.solution {k : ℕ} {r : OW l O} {f : ZMod a → A O K}
    (h : iR K t ϖ (fun _ => EIn l e _) ^ k * r = iR K t ϖ f) : ∃ y, ϖ.iW t K y = r := by
  let u := Eunit O K l e
  have h1 : ϖ.iW t K (fun _ => (u : invE l e (A O K))) = iR K t ϖ (fun _ => EIn l e _) :=
    ϖ.iW_of_mem t K fun _ => EIn l e _
  have h2 : ϖ.iW t K (fun _ => ((u⁻¹ : (invE l e (A O K))ˣ) : invE l e (A O K))) *
      iR K t ϖ (fun _ => EIn l e _) = 1 := by
    rw [← h1, ← map_mul, ← map_one (ϖ.iW t K)]
    exact congrArg _ (funext fun _ => u.inv_mul)
  refine ⟨(fun _ => ((u⁻¹ : (invE l e (A O K))ˣ) : invE l e (A O K))) ^ k *
    fun τ => ⟨f τ, le_away _ _ (f τ).2⟩, ?_⟩
  rw [map_mul, map_pow, ϖ.iW_of_mem t K f]
  change _ * iR K t ϖ f = _
  rw [← h, ← mul_assoc, ← mul_pow, h2, one_pow, one_mul]
end GlobalTheory.BKReal.OfCrystal
