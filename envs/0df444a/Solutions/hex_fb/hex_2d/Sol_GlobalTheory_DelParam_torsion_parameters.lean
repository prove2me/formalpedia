-- Prove2me | solution 1 for GlobalTheory.DelParam.torsion_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:09:06.855691+00:00
-- url     : https://prove2.me/submissions/b75883aa-4630-4194-8735-047f21ced5dc

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Theorems.hex_c4.hex_be.Thm_GlobalTheory_DelParam_card_eq
import Theorems.hex_c2.hex_64.Thm_GlobalTheory_DelParam_norm_ring
import Theorems.hex_4d.hex_c3.Thm_GlobalTheory_DelParam_trace_ring
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_NL_CycRing_rings_cyclotomic
import Theorems.hex_48.hex_97.Thm_GlobalTheory_TorsionCard_red_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.CycFr GlobalTheory.WachTie GlobalTheory.TorsionCard
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; W.s = 1 → l ≠ 2 → W.DelF.card = (l - 1) / Module.finrank ↥(K0 K) ↥K.1 ∧ (∃ π' E', wachRingRelations W (Module.finrank ↥(K0 K) ↥K.1) ((l - 1) / Module.finrank ↥(K0 K) ↥K.1) π' E') ∧ (Module.finrank ↥(K0 K) ↥K.1 = 1 → wachRingRelations W 1 (l - 1) W.π₀ (fun _ => Polynomial.X + Polynomial.C ((l : ℕ) : ↥(OL LL)))) := by
  intro D HW l _ K s LL h W hs hl
  obtain rfl : 1 = s := hs.symm.trans ((HW l).W_s K s LL h)
  obtain ⟨χ, hχ, -, -, -, -, -, hk⟩ := GlobalTheory.NL.CycRing.rings_cyclotomic D HW l K 1 LL h
  have hc := GlobalTheory.DelParam.card_eq (HW l) h hl
  refine ⟨hc, ?_, GlobalTheory.DelParam.trace_ring (HW l) h hl⟩
  rw [← hc]
  refine GlobalTheory.DelParam.norm_ring (HW l) h hl χ hχ fun x hx => hk x ?_
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, ← GlobalTheory.TorsionCard.red_val, hx]
  simp
