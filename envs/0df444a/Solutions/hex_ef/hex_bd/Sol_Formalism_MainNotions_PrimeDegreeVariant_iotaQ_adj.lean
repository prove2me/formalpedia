-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.iotaQ_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:18.117142+00:00
-- url     : https://prove2.me/submissions/e4eb0732-1bbd-4522-815e-c824bc8ef4ef

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
    (S : RowSide D EE) (hV : ThetaUpInV0Side S) (μ : D.what₂.Tup) (x : EE) :
    S.iotaQ μ (LinearMap.adjoint (S.iotaQ μ) x) = S.iota μ (S.thetaUp μ x) := by
  have hyV : S.thetaUp μ x ∈ S.V0 μ := hV μ (LinearMap.mem_range_self _ _)
  set q := LinearMap.adjoint (S.iotaQ μ) x with hq
  have hqQ : (q : S.Amb μ) ∈ S.V0 μ ⊓ (S.Usp μ)ᗮ := q.2
  obtain ⟨hqV, -⟩ := Submodule.mem_inf.mp hqQ
  have hperp : ∀ w (hw : w ∈ S.Qsp μ), @inner ℂ _ _ w (S.thetaUp μ x - (q : S.Amb μ)) = 0 := by
    intro w hw
    have h1 : @inner ℂ _ _ w (S.thetaUp μ x) = @inner ℂ _ _ (S.iota μ w) x :=
      LinearMap.adjoint_inner_right (S.iota μ) w x
    have h2 : @inner ℂ _ _ w (q : S.Amb μ) = @inner ℂ _ _ (S.iota μ w) x := by
      have := LinearMap.adjoint_inner_right (S.iotaQ μ) ⟨w, hw⟩ x
      exact this
    rw [inner_sub_right, h1, h2, sub_self]
  have hz : S.thetaUp μ x - (q : S.Amb μ) ∈ S.V0 μ := Submodule.sub_mem _ hyV hqV
  obtain ⟨u, hu, w', hw', hdec⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := S.Usp μ) (S.thetaUp μ x - (q : S.Amb μ))
  have huV : u ∈ S.V0 μ := (Submodule.mem_inf.mp hu).1
  have hw'Q : w' ∈ S.Qsp μ := by
    show w' ∈ S.V0 μ ⊓ (S.Usp μ)ᗮ
    refine Submodule.mem_inf.mpr ⟨?_, hw'⟩
    have hw'eq : w' = (S.thetaUp μ x - (q : S.Amb μ)) - u := by
      rw [hdec]
      abel
    rw [hw'eq]
    exact Submodule.sub_mem _ hz huV
  have hw0 : w' = 0 := by
    have e1 := hperp w' hw'Q
    have e2 : @inner ℂ _ _ w' u = 0 := Submodule.inner_left_of_mem_orthogonal hu hw'
    rw [hdec, inner_add_right, e2, zero_add] at e1
    exact inner_self_eq_zero.mp e1
  rw [hw0, add_zero] at hdec
  have hker : S.iota μ (S.thetaUp μ x - (q : S.Amb μ)) = 0 := by
    rw [hdec]
    exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp hu).2
  rw [map_sub, sub_eq_zero] at hker
  exact hker.symm
end Formalism.MainNotions.PrimeDegreeVariant
