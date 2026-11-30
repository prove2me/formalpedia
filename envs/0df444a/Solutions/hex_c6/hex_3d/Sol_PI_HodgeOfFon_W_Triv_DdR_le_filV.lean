-- Prove2me | solution 1 for PI.HodgeOfFon.W.Triv.DdR_le_filV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:40:47.390578+00:00
-- url     : https://prove2.me/submissions/86da0004-e689-420c-8bf4-9e876b416e9c

import Mathlib
import Definitions.hex_5c.hex_03.Def_Formalism_PeriodIntegrals_HodgeOfFon
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Theorems.hex_3c.hex_7d.Thm_PI_HodgeOfFon_W_Triv_fil_antitone
import Theorems.hex_ea.hex_1f.Thm_PI_HodgeOfFon_W_Triv_coordE_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.HodgeOfFon PI.HodgeOfFon.W PI.HodgeOfFon.W.Triv
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
variable {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable [DecidableEq (Basis.ofVectorSpaceIndex Qp V)]
namespace PI.HodgeOfFon.W.Triv
theorem _root_.solution (ρ : Representation LL G V) (hρ : ∀ g x, ρ g x = x) {a : ℤ} (ha : a ≤ 0)
    {x : V ⊗[Qp] BdR} (hx : x ∈ DdR PD ρ) : x ∈ FilV PD (LL := LL) (V := V) a := by
  have hx' : x = (coordE (BdR := BdR) V).symm (coordE V x) := (LinearEquiv.symm_apply_apply _ x).symm
  rw [hx', TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, hc⟩ := coordE_fixed PD ρ hρ hx i
  have hmem : coordE V x i ∈ PD.Fil a := by
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    exact (fil_antitone PD ha) ((PD.Fil 0).smul_mem c PD.one_mem)
  exact ⟨_ ⊗ₜ ⟨_, hmem⟩, by rw [TensorProduct.AlgebraTensorModule.map_tmul]; rfl⟩
end PI.HodgeOfFon.W.Triv
