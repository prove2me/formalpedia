-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.isUnit_of_isUnit_mod_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:41:46.048141+00:00
-- url     : https://prove2.me/submissions/87e8c4f4-ac05-4c02-a5c9-ace26796a48d

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_e9.hex_9c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_IdempotentMemInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    [Fintype (K →ₐ[Qp] LL)]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (x : W.EE)
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span {((PD.p : ℕ) : W.EE)}) x)) : IsUnit x := by
  have hc := W.EE_complete
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : W.EE ⧸ Ideal.span {((PD.p : ℕ) : W.EE)})
  have h1 : x * w - 1 ∈ Ideal.span {((PD.p : ℕ) : W.EE)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw, ← hu, Units.mul_inv, map_one,
      sub_self]
  have h2 := Ideal.isUnit_of_sub_one_mem_jacobson_bot _
    (IsAdicComplete.le_jacobson_bot (I := Ideal.span {((PD.p : ℕ) : W.EE)}) h1)
  exact isUnit_of_mul_isUnit_left h2
end Formalism.MainNotions.N.Ln03.Pf
