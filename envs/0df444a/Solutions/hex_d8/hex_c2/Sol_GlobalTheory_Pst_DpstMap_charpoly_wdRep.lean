-- Prove2me | solution 1 for GlobalTheory.Pst.DpstMap.charpoly_wdRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:22:55.423671+00:00
-- url     : https://prove2.me/submissions/6233f221-b19c-45f1-88ad-d28a9f6bbead

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Theorems.hex_95.hex_23.Thm_GlobalTheory_Pst_DpstMap_commute_isNilpotent_of_unipotent
import Theorems.hex_72.hex_89.Thm_GlobalTheory_WeilDeligne_charpoly_eq_of_isNilpotent_sub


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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.DpstMap
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw)
  {LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V]
  (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V) [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)]
namespace GlobalTheory.Pst.DpstMap
theorem _root_.solution (σ : ↥(Weil h)) :
    ((wdRep P ι Bw h hj ρ).ρ σ).charpoly = (wdRho P ι Bw h hj ρ σ).charpoly := by
  obtain ⟨u, -, hu, -, hcomm, hρ⟩ := wdRep_spec P ι Bw h hj ρ
  obtain ⟨h1, h2⟩ := commute_isNilpotent_of_unipotent u hu (deg σ) (hcomm σ) (hρ σ)
  exact GlobalTheory.WeilDeligne.charpoly_eq_of_isNilpotent_sub h1 h2
end GlobalTheory.Pst.DpstMap
