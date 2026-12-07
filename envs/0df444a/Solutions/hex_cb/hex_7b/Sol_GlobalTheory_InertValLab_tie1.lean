-- Prove2me | solution 1 for GlobalTheory.InertValLab.tie1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:36.436117+00:00
-- url     : https://prove2.me/submissions/ab74c671-6f94-4d65-8c28-e8334f98ce72

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_56.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatchedSphericalPairsCommuteCompositeLiftStatement
import Definitions.hex_15.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabelThetaLiftSpaceIffDualStatement
import Definitions.hex_7e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorsRowsRationalSelfAdjointLabelsStatement
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasingStatement
import Definitions.hex_62.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualAntitoneListIffInertPrimeHeckeExponents
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_76.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertValuesIffInertLabelsCarriedEigensystems
import Theorems.hex_17.hex_91.Thm_GlobalTheory_InertValLab_conjIdeal_eq_conjPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
noncomputable section
open GlobalTheory GlobalTheory.InertValLab
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.InertValLab
theorem _root_.solution (R : RealDat3 D A3 Ks) (hIn : R.IsInert) (hAll : R.AllPlaces) (P : Pl D.host.E)
    (hP : Good R.toRealDat A3.A.μ0 P) (hc : conjPl P = P) : ∃ Q : A3.okI A3.A.μ0, R.plI Q.1 = P := by
  have hPg : P ∉ R.Pg := fun h => (hP P (Or.inl h)).1 rfl
  have hPQ : P ∉ R.Q A3.A.μ0 := fun h => (hP P (Or.inr h)).1 rfl
  have hcj : Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) P.asIdeal = P.asIdeal := by rw [conjIdeal_eq_conjPl, hc]
  have hSb : P ∉ (R.Sb : Set (Pl D.host.E)) := by
    rw [Finset.mem_coe, show R.Sb = R.Pg from hAll]; exact hPg
  obtain ⟨Q0, hQ0⟩ := hIn.onto P ⟨hcj, hSb⟩
  refine ⟨⟨Q0, (hIn.tie.okI A3.A.μ0 Q0).2 ?_⟩, hQ0⟩
  rw [hQ0]
  refine ⟨hcj, ?_⟩
  rintro (h | h)
  · exact hSb h
  · exact hPQ h
end GlobalTheory.InertValLab
