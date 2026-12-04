-- Prove2me | solution 1 for GlobalTheory.Published.DeRhamPotSemistable.coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:26:10.020048+00:00
-- url     : https://prove2.me/submissions/687fe72b-ec73-47b6-a65d-09a40847fc3b

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Theorems.hex_c7.hex_8b.Thm_GlobalTheory_PstCoeff_isDR_resQ_iff
import Theorems.hex_b1.hex_9d.Thm_GlobalTheory_PstCoeff_isPst_resQ_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DeRhamPotSemistable
open GlobalTheory.PstCoeff
variable (h : DeRhamPotSemistable) {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
  (T : LocTied l P AI) {K : FinExt l}
include h T
namespace GlobalTheory.Published.DeRhamPotSemistable
theorem _root_.solution {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
    [FiniteDimensional LL V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V]
    (ρ : Representation LL ↥(GK K) V) (hc : ∀ v : V, Continuous fun g => ρ g v) (hV : IsDR (P.PD K) ρ) :
    IsPst P ρ :=
  haveI : FiniteDimensional ℚ_[l] V := Module.Finite.trans LL V
  (isPst_resQ_iff P ρ).mp (h l P AI ⟨T⟩ K V (resQ ρ) hc ((isDR_resQ_iff P ρ).mpr hV))
end GlobalTheory.Published.DeRhamPotSemistable
