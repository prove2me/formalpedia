-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BKTorsion.right_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:47:58.45927+00:00
-- url     : https://prove2.me/submissions/48cf804c-47f1-47f1-869b-24f69c303006

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
import Definitions.hex_78.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEuler
import Theorems.hex_80.hex_e1.Thm_GlobalTheory_CompanionTheory_BKTorsion_io_Z1D
import Theorems.hex_50.hex_2b.Thm_GlobalTheory_CompanionTheory_BKTorsion_mem_HfQ
import Theorems.hex_6f.hex_cc.Thm_GlobalTheory_CompanionTheory_BKTorsion_mem_HfQ_iff_io
import Theorems.hex_5c.hex_f2.Thm_GlobalTheory_CompanionTheory_BKTorsion_cupQ_red_left
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_a4.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cobO_congr
import Theorems.hex_d7.hex_27.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cup_eq_pairing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL) {a : O} (ha : a ≠ 0)
include hd hL1 ha
namespace GlobalTheory.CompanionTheory.BKTorsion
theorem _root_.solution (hO : GoodO (Qp := Qp) LL O) (hB : bkBCore PD) (hA : IsDR PD A.ρ)
    (hI : StableSub LA (aT LA a)) (hI' : StableSub LA' (aT LA' a))
    {c' : G → ↥LA'.T ⧸ aT LA' a} (hc' : c' ∈ quotientCocycles LA' _ hI') :
    c' ∈ HfQ PD LA' _ hI' ↔ ∀ c ∈ HfQ PD LA _ hI, CobO PD L1 (cupQ LA LA' P a c c') := by
  have hz := io_Z1D LA' ha hI' hc'
  have key : ∀ d : ↥(latticeCocycles LA), CobO PD L1 (cupLD LA' P d (fun g => io LA' a (c' g))) ↔
      CobO PD L1 (cupQ LA LA' P a (redT LA _ d) c') := fun d =>
    cobO_congr PD L1 _ _ fun x => by
      rw [cupQ_red_left PD hd L1 hL1 ha]
      exact (congrFun (cup_eq_pairing PD hd L1 hL1 ⟨_, hz⟩ d) x).symm
  rw [mem_HfQ_iff_io PD LA' ha, (hB LL O hO L1 hL1 A A' LA LA' P hA hd).1 _ hz]
  constructor
  · intro h c hc
    obtain ⟨d, hd', rfl⟩ := (mem_HfQ PD LA _ hI c).1 hc
    exact (key d).1 (h _ hd')
  · intro h d hd'
    exact (key ⟨d, hd'.1⟩).2 (h _ ((mem_HfQ PD LA _ hI _).2 ⟨⟨d, hd'.1⟩, hd', rfl⟩))
end GlobalTheory.CompanionTheory.BKTorsion
