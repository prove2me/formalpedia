-- Prove2me | solution 1 for GlobalTheory.PstLaws.unr_wdPst_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:37.140595+00:00
-- url     : https://prove2.me/submissions/2abe30ad-763d-4eef-a1b9-af78ac6ad35b

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonVEqZeroIffMemRangeCrisIncl
import Definitions.hex_f8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureMulVOfFinrankEq
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Theorems.hex_71.hex_56.Thm_GlobalTheory_PstLaws_isCrys_iff
import Theorems.hex_1c.hex_91.Thm_GlobalTheory_PstLaws_wdN_eq_zero_iff
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_PstLaws_actD_eq_one_of_wdMk
import Theorems.hex_f4.hex_de.Thm_GlobalTheory_PstLaws_exists_ine_of_fix
import Theorems.hex_4a.hex_ad.Thm_GlobalTheory_PstLaws_ine_mem_fix
import Theorems.hex_9f.hex_ca.Thm_GlobalTheory_Pst_unr_wdPst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstLaws
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw)
include hj
variable (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V)
namespace GlobalTheory.PstLaws
theorem _root_.solution (hV : IsPst P ρ) : (wdPst P ι Bw h hj ρ).unr ↔ IsCrys (P.PD Bw.Kw) ρ := by
  rw [unr_wdPst ι Bw h hj hV, isCrys_iff P ρ hV, wdN_eq_zero_iff]
  refine and_congr_right fun _ => ⟨fun H g hg => ?_, fun H σ x => ?_⟩
  · obtain ⟨σ, rfl⟩ := exists_ine_of_fix Bw h hj g hg
    exact actD_eq_one_of_wdMk P ρ ι _ (H σ)
  · rw [H _ (ine_mem_fix Bw h hj σ), End.one_apply]
end GlobalTheory.PstLaws
