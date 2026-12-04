-- Prove2me | solution 1 for GlobalTheory.PstLaws.span_invariants_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:54:10.042964+00:00
-- url     : https://prove2.me/submissions/ac21614e-ae1e-4d33-8bf3-16f38d530dfb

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
import Theorems.hex_1d.hex_9e.Thm_GlobalTheory_PstLaws_mem_span_invariants
import Theorems.hex_6a.hex_0b.Thm_GlobalTheory_PstLaws_mem_of_fix_invariants
import Theorems.hex_97.hex_6e.Thm_GlobalTheory_PstLaws_finite_quotient
import Theorems.hex_36.hex_5c.Thm_GlobalTheory_Pst_actD_mulD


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
variable (P : LocPrime l) {K LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V)
namespace GlobalTheory.PstLaws
theorem _root_.solution (hI : IneTriv P ρ) :
    Submodule.span ↥(MaximalUnramifiedExtension l) {y : DpstUr P ρ | ∀ g, actD P ρ g ((toUr P ρ).symm y) = (toUr P ρ).symm y} = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  let S : Subgroup ↥(GK K) := vecStab (actD P ρ) ((toUr P ρ).symm x)
  obtain ⟨K', hK'⟩ := (mem_Dpst P ρ).mp ((toUr P ρ).symm x).2
  have hK'' : ∀ g : ↥(GK K), (g : GQ l) ∈ GK K' → g ∈ S := fun g hg => Subtype.ext (hK' g hg)
  have := finite_quotient K' S hK''
  let a : ↥(GK K) → DpstUr P ρ →+ DpstUr P ρ := fun g => (actD P ρ g).toAddMonoidHom
  have h1 : ∀ g h y, a (g * h) y = a g (a h y) :=
    fun g h y => LinearMap.congr_fun (map_mul (actD P ρ) g h) ((toUr P ρ).symm y)
  have h2 : ∀ (g : ↥(GK K)) (c : ↥(MaximalUnramifiedExtension l)) y, a g (c • y) = kurAct (g : GQ l) c • a g y :=
    fun g c y => LinearMap.congr_fun (actD_mulD P ρ g c (kurAct (g : GQ l) c) rfl) ((toUr P ρ).symm y)
  have h3 : ∀ s ∈ S, a s x = x := fun _ hs => hs
  have h4 : ∀ g : ↥(GK K), (g : GQ l) ∈ (MaximalUnramifiedExtension l).fixingSubgroup → g ∈ S :=
    fun g hg => LinearMap.congr_fun (hI g hg) ((toUr P ρ).symm x)
  exact mem_span_invariants (fun g : ↥(GK K) => kurAct (g : GQ l)) a (fun _ => rfl) (fun _ _ _ => rfl)
    h1 h2 x S h3 (mem_of_fix_invariants K' S h4 hK'')
end GlobalTheory.PstLaws
