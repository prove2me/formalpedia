-- Prove2me | solution 1 for GlobalTheory.OneMapRefCompare.one_map_typings_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:13:33.567614+00:00
-- url     : https://prove2.me/submissions/f16c0a83-6631-4946-95c5-5e0613bb7327

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_1d.hex_0a.Thm_GlobalTheory_OneMapRefCompare_cover_const
import Theorems.hex_33.hex_cf.Thm_GlobalTheory_OneMapRefCompare_equivAt_iff
import Theorems.hex_65.hex_a6.Thm_GlobalTheory_OneMapRefCompare_identity_iff
import Theorems.hex_7e.hex_0e.Thm_GlobalTheory_OneMapRefCompare_nonempty_data
import Theorems.hex_5b.hex_f2.Thm_GlobalTheory_OneMapRefCompare_phRat_of_rationalLaw
import Theorems.hex_f7.hex_5b.Thm_GlobalTheory_OneMapRefCompare_pins_of_secondPins
import Theorems.hex_56.hex_40.Thm_GlobalTheory_OneMapRefCompare_row_iff
import Theorems.hex_bc.hex_c2.Thm_GlobalTheory_OneMapRefCompare_secondAt_firstOf
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_OneMapRefCompare_secondPins_of_pins
import Theorems.hex_61.hex_61.Thm_GlobalTheory_OneMapRefCompare_secondRowField_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Closed
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
  (i : Fin D.R.m)
set_option maxHeartbeats 1000000
theorem firstRow_iff : FirstRow T R F κ v₀ i ↔ SecondRowField T R F κ v₀ i := by
  refine forall_congr' fun hC => forall_congr' fun ⟨fw⟩ => ?_
  have hn := (fw.kap i (D.eTau.symm 1)).2.2
  constructor
  · intro H c' hle hV jL lev c0' io dδ Cl _ h La Nc gam vol ep w hF h1 h2 h3
    classical
    obtain ⟨X, hR, hP⟩ := pins_of_secondPins hle hV jL lev c0' io dδ h La Nc gam vol ep w _ (κ i) fw.laws hC h1 h2 h3
    refine (secondAt_firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w _ (κ i) fw.laws.pins.2.1.2 h2.2.2 X).1
      ((row_iff _ (κ i) _ h fw.laws hC hn hF hP hR).1 ?_)
    have key : ∀ O : OMDat T.toCore R i Unit fun _ => A.μ0, O.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange ∧
        O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0) →
          ∃ cc ph, O.OneMapOf (κ i) (v₀ i (sg0 D A)) cc ph := fun O => by
      have := H (Function.update (fun j => (nonempty_data T R fw.laws hle jL j).some) i O)
      unfold OMPins OneMapRow0 at this
      rwa [Function.update_self] at this
    exact key _ ⟨hF, hP⟩
  · intro H O hO
    obtain ⟨h, hR, h1, h2, h3⟩ := secondPins_of_pins (O i) (κ i) _ hO.2
    exact (row_iff (O i) (κ i) _ h fw.laws hC hn hO.1 hO.2 hR).2 (H _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ hO.1 h1 h2 h3)
end Closed
end GlobalTheory.OneMapRefCompare
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
  (i : Fin D.R.m)
set_option maxHeartbeats 1000000
theorem solution :
    (R.Char F → FWTie T R κ v₀ →
      (∀ O : OMDat T.toCore R i Unit fun _ => A.μ0,
        O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0) →
        (∃ h, Reads O (v₀ i (sg0 D A)) h ∧ SecondPins O (κ i) (v₀ i (sg0 D A)) h) ∧
        (∀ cc, O.EquivAt (κ i) cc ↔ LevelLaw T R i O.hle O.hV (wtA (κ i)) (κ i).n O.lev2 cc) ∧
        (∃ u : O.c'.F, (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ (O.dδ ()).cδ = (O.dδ ()).eF u • 1 ∧
          ∀ h, Reads O (v₀ i (sg0 D A)) h → ∀ cc ph, GlobalTheory.PhaseRational.IdentityAt O (κ i) cc ph ↔
            (∀ k, ‖cc k‖ = 1) ∧ ‖ph‖ = 1 ∧ ∃ z ∈ Subgroup.center G, ∃ ze ∈ D.what₂.embLL.toRatAlgHom.fieldRange,
              (∃ m : ℕ, 0 < m ∧ ze ^ m = 1) ∧ ClassSum O (κ i) (v₀ i (sg0 D A)) cc h (κ i).n ((ze * u)⁻¹ * ph) z) ∧
        (∀ cc ph, O.EquivAt (κ i) cc → RationalLaw T R i O.hle O.hV (wtA (κ i)) (κ i).n (v₀ i (sg0 D A)) cc ph →
          O.PhRat (κ i) (v₀ i (sg0 D A)) cc ph) ∧
        (O.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange → ∀ h, Reads O (v₀ i (sg0 D A)) h →
          ((∃ cc ph, O.OneMapOf (κ i) (v₀ i (sg0 D A)) cc ph) ↔ SecondAt O (κ i) (v₀ i (sg0 D A)) h))) ∧
      ∀ (c' : Coeff T.Q.l) (hle : T.Q.c.F ≤ c'.F) (hV : T.V ((i : ℕ) + 1) (sigB T hle) = Wc D i) jL lev c0' io dδ
        (Cl : Type) [Fintype Cl] (h : Cl → GA D (Vc D i)) La Nc gam vol ep w,
        LiftPins T R i (wtA (κ i)) (v₀ i (sg0 D A)) lev c0' io jL → CoverPins T R i dδ →
        ClassPins T R i c0' dδ h La Nc gam vol ep w →
        ∃ X : Extra (Cl := Cl) dδ,
          Reads (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w (v₀ i (sg0 D A)) X) (v₀ i (sg0 D A)) h ∧
          (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w (v₀ i (sg0 D A)) X).Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i)
            (T.x₀ ((i : ℕ) + 1) (sigB T hle)) ∧
          (SecondAt (firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w (v₀ i (sg0 D A)) X) (κ i) (v₀ i (sg0 D A)) h ↔
            OneMapAt T R i hle hV (wtA (κ i)) (κ i).n (v₀ i (sg0 D A)) lev c0' io dδ h La Nc gam vol ep w)) ∧
    (FirstRow T R F κ v₀ i ↔ SecondRowField T R F κ v₀ i) ∧
    (OneMapRef T R F κ v₀ i → FirstRow T R F κ v₀ i) := by
  refine ⟨fun hC fw => ⟨fun O hP => ?_, fun c' hle hV jL lev c0' io dδ Cl _ h La Nc gam vol ep w h1 h2 h3 => ?_⟩,
    firstRow_iff T R F κ v₀ i, fun H => (firstRow_iff T R F κ v₀ i).2 (secondRowField_of T R F κ v₀ i H)⟩
  · have hn := (fw.kap i (D.eTau.symm 1)).2.2
    obtain ⟨u, ⟨m, hm, hu⟩, hd⟩ := cover_const O (κ i) _ fw.laws hC.lev hP
    exact ⟨secondPins_of_pins O _ _ hP, fun cc => equivAt_iff O _ cc fw.laws.toLawsM hP.act.1,
      ⟨u, ⟨m, hm, hu⟩, hd, fun h hR cc => identity_iff O _ _ cc h fw.laws.toLawsM hP.act.2 hC.thP.thF_mem
        (hn.trans (D.sp.V_rank _ (Nat.le_add_left _ _) i.2).symm) hR.1 hR.2
        (fun e => by rw [e, zero_pow hm.ne'] at hu; exact zero_ne_one hu) hd⟩,
      fun cc _ hE => phRat_of_rationalLaw O _ _ cc hE hC.grp.chiW hC.thP.thG,
      fun hF h hR => row_iff O _ _ h fw.laws hC hn hF hP hR⟩
  · obtain ⟨X, hR, hP⟩ := pins_of_secondPins hle hV jL lev c0' io dδ h La Nc gam vol ep w _ (κ i) fw.laws hC h1 h2 h3
    exact ⟨X, hR, hP, secondAt_firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w _ (κ i) fw.laws.pins.2.1.2 h2.2.2 X⟩
