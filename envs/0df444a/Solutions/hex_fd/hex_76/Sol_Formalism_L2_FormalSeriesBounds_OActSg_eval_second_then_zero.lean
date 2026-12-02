-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSg.eval_second_then_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:47.434681+00:00
-- url     : https://prove2.me/submissions/62becf81-cb3d-4a84-b14b-27959fb80b88

import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActSg
open PartialDerivEval LogEx OActLog
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActSg
theorem _root_.solution (f : PS C 1 dd) :
    ev (n := 1) ![pt C dd 0, 0] (ev (n := 2) ![pt C dd 1] f) = MvPowerSeries.C (constantCoeff f) := by
  have ha : MvPowerSeries.HasSubst
      (fun p : Fin 1 × Fin dd => (![pt C dd 1] : Fin 1 → Pt C 2 dd) p.1 p.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun p => by simp [pt])
  have hb : MvPowerSeries.HasSubst
      (fun p : Fin 2 × Fin dd => (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) p.1 p.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun p => by
      rcases p with ⟨j, i⟩
      fin_cases j <;> simp [pt])
  unfold ev
  rw [MvPowerSeries.subst_comp_subst_apply ha hb]
  have hX : (fun s : Fin 1 × Fin dd => MvPowerSeries.subst
      (fun p : Fin 2 × Fin dd => (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) p.1 p.2)
      ((![pt C dd 1] : Fin 1 → Pt C 2 dd) s.1 s.2)) = 0 := by
    funext s
    rcases s with ⟨j, i⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    show MvPowerSeries.subst (fun p : Fin 2 × Fin dd => (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) p.1 p.2)
      (MvPowerSeries.X ((1 : Fin 2), i)) = 0
    rw [MvPowerSeries.subst_X hb]
    rfl
  rw [hX, MvPowerSeries.subst_zero_eq_C_constantCoeff]
  simp
end Formalism.L2.FormalSeriesBounds.OActSg
