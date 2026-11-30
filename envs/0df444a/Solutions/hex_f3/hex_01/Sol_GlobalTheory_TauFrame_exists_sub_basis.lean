-- Prove2me | solution 1 for GlobalTheory.TauFrame.exists_sub_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:11:53.881136+00:00
-- url     : https://prove2.me/submissions/0212f524-a8c2-47e2-9f12-f311280e3d2a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.TauFrame
namespace GlobalTheory.TauFrame
theorem _root_.solution {C : Type} [Field C] {d r : ℕ} (f : Fin d → Fin r → C)
    (hf : Submodule.span C (Set.range f) = ⊤) :
    ∃ κ : Fin r → Fin d, LinearIndependent C (fun k => f (κ k)) := by
  obtain ⟨ι, a, ha, hsp, hli⟩ := exists_linearIndependent' C f
  haveI : Finite ι := Finite.of_injective a ha
  haveI := Fintype.ofFinite ι
  have hb := Module.finrank_eq_card_basis (Module.Basis.mk hli (by rw [hsp, hf]))
  rw [Module.finrank_fin_fun] at hb
  let e : Fin r ≃ ι := (Fintype.equivFinOfCardEq hb.symm).symm
  exact ⟨a ∘ e, hli.comp e e.injective⟩
end GlobalTheory.TauFrame
