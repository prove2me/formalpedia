-- Prove2me | solution 1 for GlobalTheory.Cusp.le_wittIndex_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:34:07.263357+00:00
-- url     : https://prove2.me/submissions/b7703464-9e46-4c79-a8e1-eb993379cd66

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_7a.hex_7c.Thm_GlobalTheory_Cusp_le_perp_of_le
import Theorems.hex_b5.hex_2d.Thm_GlobalTheory_Cusp_isGreatest_wittIndex
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (V : HSpace E)
variable {V}
namespace GlobalTheory.Cusp
theorem _root_.solution {i : ℕ} :
    i ≤ wittIndex V ↔ ∃ W : Submodule E V.V, W ≤ perp V W ∧ Module.finrank E W = i := by
  refine ⟨fun h => ?_, fun h => (isGreatest_wittIndex V).2 h⟩
  obtain ⟨W, hW, e⟩ := (isGreatest_wittIndex V).1
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := E) (M := W) (h.trans e.ge)
  refine ⟨_, le_perp_of_le (Submodule.span_le.2 ?_) hW, (finrank_span_eq_card (hf.map' W.subtype W.ker_subtype)).trans
    (Fintype.card_fin i)⟩
  rintro _ ⟨a, rfl⟩
  exact (f a).2
end GlobalTheory.Cusp
