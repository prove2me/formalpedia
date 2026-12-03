-- Prove2me | solution 1 for Formalism.MainNotions.N.KDim.rank_le_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:47:21.659035+00:00
-- url     : https://prove2.me/submissions/30eb65f7-5373-49da-b224-a27ac71c9e1b

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Theorems.hex_c1.hex_db.Thm_Formalism_MainNotions_N_KDim_count_eq
import Theorems.hex_a6.hex_3e.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_h0W


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KDim
open Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [Fintype (K →ₐ[Qp] LL)]
namespace Formalism.MainNotions.N.KDim
theorem _root_.solution (hBK : BlochKatoDim PD LL) (hS : Splits LL (K := K) (Qp := Qp))
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [FiniteDimensional LL V] [TopologicalSpace V] [IsModuleTopology LL V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul LL V] (ρ : Representation LL G V)
    {W : Type} [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]
    [FiniteDimensional LL W] [TopologicalSpace W] [IsModuleTopology LL W] [IsTopologicalAddGroup W]
    [ContinuousConstSMul LL W] (ρW : Representation LL G W)
    (hcV : ∀ x, Continuous fun g => ρ g x) (hcW : ∀ x, Continuous fun g => ρW g x)
    (hcrV : IsCrys PD ρ) (hcrW : IsCrys PD ρW) (hlowV : FilLow PD ρ) (hlowW : FilLow PD ρW)
    (hneg : ∀ τ a, a < 0 → multV PD ρ τ a = multV PD ρW τ a) (h0W : H0V ρW = ⊥)
    (hfin : FiniteDimensional LL (FiniteCohomology PD ρ)) :
    Module.rank LL (FiniteCohomology PD ρ) ≤ ((finrank LL (FiniteCohomology PD ρW) + finrank LL ↥(H0V ρ) : ℕ) : Cardinal) := by
  have h := count_eq PD hBK hS ρ ρW hcV hcW hcrV hcrW hlowV hlowW hneg h0W
  have h' : finrank LL (FiniteCohomology PD ρ) = finrank LL (FiniteCohomology PD ρW) + finrank LL ↥(H0V ρ) := by omega
  rw [← h']
  have hlt : Module.rank LL (FiniteCohomology PD ρ) < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.mpr hfin
  first
    | exact le_of_eq (Module.finrank_eq_rank (R := LL) (M := FiniteCohomology PD ρ)).symm
    | exact (Cardinal.cast_toNat_of_lt_aleph0 hlt).symm.le
end Formalism.MainNotions.N.KDim
