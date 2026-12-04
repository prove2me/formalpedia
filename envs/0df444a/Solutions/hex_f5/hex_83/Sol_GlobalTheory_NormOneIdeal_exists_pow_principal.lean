-- Prove2me | solution 1 for GlobalTheory.NormOneIdeal.exists_pow_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:24:20.315991+00:00
-- url     : https://prove2.me/submissions/7e4130f8-4226-453c-967d-820411c785a0

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open GlobalTheory GlobalTheory.NormOneIdeal
namespace GlobalTheory.NormOneIdeal
theorem _root_.solution {E : Type} [Field E] [NumberField E]
    (I : (Submodule (𝓞 E) E)ˣ) :
    ∃ (h : ℕ) (z : E), 0 < h ∧ (I : Submodule (𝓞 E) E) ^ h = Submodule.span (𝓞 E) {z} := by
  let e := FractionalIdeal.unitsMulEquivSubmodule (S := nonZeroDivisors (𝓞 E)) (P := E)
  let F := e.symm I
  have hF : ClassGroup.mk E (F ^ Fintype.card (ClassGroup (𝓞 E))) = 1 := by
    rw [map_pow, pow_card_eq_one]
  obtain ⟨z, hz⟩ := ClassGroup.mk_eq_one_iff.1 hF
  refine ⟨Fintype.card (ClassGroup (𝓞 E)), z, Fintype.card_pos, ?_⟩
  rw [← hz]
  have : e (F ^ Fintype.card (ClassGroup (𝓞 E))) = I ^ Fintype.card (ClassGroup (𝓞 E)) := by
    rw [map_pow, MulEquiv.apply_symm_apply]
  rw [← Units.val_pow_eq_pow_val, ← this]
  rfl
end GlobalTheory.NormOneIdeal
