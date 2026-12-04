-- Prove2me | solution 1 for GlobalTheory.PstLaws.exists_ine_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:53.701533+00:00
-- url     : https://prove2.me/submissions/28e67970-77d5-4623-a958-6d2f2de2b64f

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
import Theorems.hex_8d.hex_d3.Thm_GlobalTheory_FrobGen_norm_sub_lt
import Theorems.hex_d0.hex_2b.Thm_GlobalTheory_Pst_Induces_valuation_lt_one_iff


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
omit [IsAlgClosure E Ω]
namespace GlobalTheory.PstLaws
theorem _root_.solution (g : ↥(GK Bw.Kw)) (hg : (g : GQ l) ∈ (MaximalUnramifiedExtension l).fixingSubgroup) :
    ∃ σ : ↥(Ine (F := E) A), weilToGK Bw h (ineIncl h σ) = g := by
  obtain ⟨τ, rfl⟩ := Bw.e.surjective g
  refine ⟨⟨τ, τ.2, fun x hx => ?_⟩, rfl⟩
  rw [hj.valuation_lt_one_iff, map_sub, ← Bw.e_comm]
  exact GlobalTheory.FrobGen.norm_sub_lt hg _ ((hj x).mp ((A.valuation_le_one_iff x).mp hx))
end GlobalTheory.PstLaws
