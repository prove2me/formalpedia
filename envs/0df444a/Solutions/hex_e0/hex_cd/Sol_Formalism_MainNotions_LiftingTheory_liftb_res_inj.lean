-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.liftb_res_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:27:03.621156+00:00
-- url     : https://prove2.me/submissions/c89e7940-a53c-48a0-b3e9-b105beac2791

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_4e.hex_0c.Thm_Formalism_MainNotions_LiftingTheory_liftb_mk_eq_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (H : Subgroup G) (hH : H = ⊤) (T : LocLat G Qp LL O) :
    Function.Injective (Formalism.MainNotions.DeltaInvariantLattices.res H T) := by
  rw [injective_iff_map_eq_zero]
  intro κ
  induction κ using Submodule.Quotient.induction_on with
  | H c =>
    intro h0
    have h1 : (Submodule.Quotient.mk (⟨Formalism.MainNotions.DeltaInvariantLattices.resFun H T c, Formalism.MainNotions.DeltaInvariantLattices.resFun_Z1T H T c c.2⟩ :
        ↥(latticeCocycles (resLat T H))) : LatticeCohomology (resLat T H)) = 0 := h0
    rw [Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨x, hx, hxc⟩ := h1
    rw [liftb_mk_eq_zero]
    refine ⟨x, hx, ?_⟩
    funext g
    have hg : g ∈ H := hH ▸ Subgroup.mem_top g
    exact congrFun hxc ⟨g, hg⟩
end Formalism.MainNotions.LiftingTheory
