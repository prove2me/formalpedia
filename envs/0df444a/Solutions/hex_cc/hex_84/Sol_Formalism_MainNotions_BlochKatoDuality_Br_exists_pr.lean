-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.exists_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:02:22.802181+00:00
-- url     : https://prove2.me/submissions/64e28df9-3a9b-4c04-81ec-5f40bf99d77b

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_d7.hex_27.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cup_eq_pairing
import Theorems.hex_f7.hex_59.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cup_mem_cocycles
import Theorems.hex_bb.hex_46.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cup_mem_coboundaries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
variable {A A' : GRep G Qp LL O}
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution (hopen : IsOpen (Set.range (algebraMap O LL))) {A A' : GRep G Qp LL O}
    {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ} {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL}
    (hd : IsDualLat1 PD LA LA' P) (L1 : Lattice (O := O) (charRep (cycLL PD LL)))
    (hL1 : L1.T = OL O LL) :
    ∃ pr : ↥(divisibleCocycles LA') →ₗ[O] LatticeCohomology LA →ₗ[O] ReciprocityTheory.Def.H2 (repD L1) ⊤,
      ∀ (c : ↥(divisibleCocycles LA')) (d : ↥(latticeCocycles LA)), pr c (Submodule.Quotient.mk d) = 0 ↔
        CobO PD L1 (cupLD LA' P (d : G → A.V) (c : G → A'.V ⧸ LA'.T)) := by
  let pr0 : ↥(latticeCocycles LA) →ₗ[O] ↥(divisibleCocycles LA') →ₗ[O] ReciprocityTheory.Def.H2 (repD L1) ⊤ :=
    LinearMap.mk₂ O
      (fun d c => Submodule.Quotient.mk
        (⟨cupModuloIntegers PD hd L1 hL1 c d, cup_mem_cocycles PD hd L1 hL1 hopen c d⟩ :
          ↥(ReciprocityTheory.Def.Z2 (repD L1) ⊤)))
      (fun d d' c => by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (map_add _ _ _)))
      (fun a d c => by
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext (map_smul _ _ _)))
      (fun d c c' => by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (by
          show cupModuloIntegers PD hd L1 hL1 (c + c') d = _
          rw [map_add]; rfl)))
      (fun a d c => by
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext (by
          show cupModuloIntegers PD hd L1 hL1 (a • c) d = _
          rw [map_smul]; rfl)))
  have hker : (latticeCoboundaries LA).comap (latticeCocycles LA).subtype ≤ LinearMap.ker pr0 := by
    intro d hdB
    rw [LinearMap.mem_ker]
    ext c
    show (Submodule.Quotient.mk (⟨cupModuloIntegers PD hd L1 hL1 c d, cup_mem_cocycles PD hd L1 hL1 hopen c d⟩ :
          ↥(ReciprocityTheory.Def.Z2 (repD L1) ⊤)) : ReciprocityTheory.Def.H2 (repD L1) ⊤) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact cup_mem_coboundaries PD hd L1 hL1 c d hdB
  refine ⟨(Submodule.liftQ _ pr0 hker).flip, fun c d => ?_⟩
  show (Submodule.Quotient.mk (⟨cupModuloIntegers PD hd L1 hL1 c d, cup_mem_cocycles PD hd L1 hL1 hopen c d⟩ :
          ↥(ReciprocityTheory.Def.Z2 (repD L1) ⊤)) : ReciprocityTheory.Def.H2 (repD L1) ⊤) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  show cupModuloIntegers PD hd L1 hL1 c d ∈ ReciprocityTheory.Def.B2 (repD L1) ⊤ ↔ _
  rw [cup_eq_pairing]
  rfl
end Formalism.MainNotions.BlochKatoDuality.Br
