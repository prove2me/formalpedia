-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.WdRestrict.wdPst_model_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:14:50.691797+00:00
-- url     : https://prove2.me/submissions/3a96b84f-02d8-4934-b4d5-54ea4ecc6097

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
import Theorems.hex_4f.hex_f8.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_wdPst_enlarge
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_69.hex_bf.Thm_GlobalTheory_Pst_IsModel_enlarge
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω]
  [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 E')}
  {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (Bw' : LocBridge l E' Ω (Dec (F := E') A) O')
  (h : IsPlaceOver A w) (h' : IsPlaceOver A w') (hj : Induces Bw) (hj' : Induces Bw')
namespace PositivityTheory.Pf1.CLGD.WdRestrict
theorem _root_.solution {a : ℕ} {r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)} {LL₁ LL₂ : FinExt l}
    {r₁ : ↥(Dec (F := E) A) →* GL (Fin a) ↥LL₁.1} {r₂ : ↥(Dec (F := E) A) →* GL (Fin a) ↥LL₂.1}
    (m₁ : IsModel Bw r LL₁ r₁) (m₂ : IsModel Bw r LL₂ r₂) (p₁ : IsPst P (Bw.repE LL₁ r₁))
    (p₂ : IsPst P (Bw.repE LL₂ r₂)) :
    wdPst P ι Bw h hj (Bw.repE LL₁ r₁) = wdPst P ι Bw h hj (Bw.repE LL₂ r₂) := by
  have l₁ : LL₁.1 ≤ (supExt LL₁ LL₂).1 := le_sup_left
  have l₂ : LL₂.1 ≤ (supExt LL₁ LL₂).1 := le_sup_right
  have e := IsModel.unique Bw r (m₁.enlarge l₁) (m₂.enlarge l₂)
  rw [← wdPst_enlarge P ι Bw h hj l₁ r₁ p₁,
    ← wdPst_enlarge P ι Bw h hj l₂ r₂ p₂, e]
end PositivityTheory.Pf1.CLGD.WdRestrict
