-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InSRelevantW.coefX_single_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:53:24.012089+00:00
-- url     : https://prove2.me/submissions/95f81c72-e102-407a-96ce-e1e594e42092

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InSRelevantW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.InSRelevantW
theorem _root_.solution {T : E} (G : FlagG S r T) (i : Fin r) (c : E) {w : S.V}
    (hw : w ∈ G.Xa i.val) : G.coefX (c • G.e i + w) i = c := by
  classical
  have hw' := hw
  unfold FlagG.Xa at hw'
  obtain ⟨l, hl, hlw⟩ := (Finsupp.mem_span_image_iff_linearCombination E).mp hw'
  have hmem : c • G.e i + w ∈ Submodule.span E (Set.range G.e) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.span_mono (Set.image_subset_range _ _) hw')
  unfold FlagG.coefX
  rw [dif_pos hmem]
  have hrepr : G.e_indep.repr ⟨c • G.e i + w, hmem⟩ = Finsupp.single i c + l := by
    apply G.e_indep.repr_eq
    rw [map_add, Finsupp.linearCombination_single, hlw]
  rw [hrepr, Finsupp.add_apply, Finsupp.single_eq_same]
  have hli : l i = 0 := by
    by_contra hne
    have h1 := (Finsupp.mem_supported _ _).mp hl (Finsupp.mem_support_iff.mpr hne)
    exact lt_irrefl (i.1) h1
  rw [hli, add_zero]
end PI.UnitaryGroupMassFormula.InSRelevantW
