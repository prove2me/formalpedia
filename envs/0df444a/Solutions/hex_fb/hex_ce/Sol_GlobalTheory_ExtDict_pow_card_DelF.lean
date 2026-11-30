-- Prove2me | solution 1 for GlobalTheory.ExtDict.pow_card_DelF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:29:43.010763+00:00
-- url     : https://prove2.me/submissions/089486b4-2857-4bf8-9270-b2fed5a2f8ac

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K LL : FinExt l}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K)))
namespace GlobalTheory.ExtDict
theorem _root_.solution (δ : W.Gam) (hδ : δ ∈ W.DelF) : δ ^ W.DelF.card = 1 := by
  have hmem : ∀ x, x ∈ W.DelF ↔ x ∈ CommGroup.torsion W.Gam := fun x => by
    rw [W.DelF_def, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  have hc : Nat.card ↥(CommGroup.torsion W.Gam) = W.DelF.card :=
    Nat.subtype_card W.DelF hmem
  have := pow_card_eq_one' (x := (⟨δ, (hmem δ).1 hδ⟩ : ↥(CommGroup.torsion W.Gam)))
  rw [hc] at this
  exact congrArg Subtype.val this
end GlobalTheory.ExtDict
