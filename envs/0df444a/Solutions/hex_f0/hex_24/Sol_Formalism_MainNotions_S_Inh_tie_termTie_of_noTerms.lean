-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.tie_termTie_of_noTerms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:09:54.937947+00:00
-- url     : https://prove2.me/submissions/ed4cc372-2ae4-4d7a-a14a-7c54b23da281

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (h : ∀ u u', IsEmpty (D.s.Term u u')) : Nonempty (TermTie D) := by
  have hex : ∀ u, ∃ n : ℕ, (n : ℝ) = dimPi (hc := D.hcW) u := fun u =>
    ⟨_, by first | exact Nat.cast_prod _ _ | (unfold dimPi; exact Nat.cast_prod _ _)⟩
  choose nd hnd using hex
  exact ⟨{
    abelian₂ := fun t => ((h _ _).false t).elim
    fl := fun t => ((h _ _).false t).elim
    fl' := fun t => ((h _ _).false t).elim
    fixed := fun t => ((h _ _).false t).elim
    lift' := fun t => ((h _ _).false t).elim
    adm := fun t => ((h _ _).false t).elim
    conv' := fun t => ((h _ _).false t).elim
    inS_iff := fun t => ((h _ _).false t).elim
    isId_iff := fun t => ((h _ _).false t).elim
    G_eq := fun t => ((h _ _).false t).elim
    rel_iff := fun t => ((h _ _).false t).elim
    FeqF_iff := fun t => ((h _ _).false t).elim
    id_G := fun t => ((h _ _).false t).elim
    gen_iff := fun t => ((h _ _).false t).elim
    pt_cell := fun t => ((h _ _).false t).elim
    pLam := fun p => ((h _ _).false (D.s.pfst p)).elim
    pfl := fun p => ((h _ _).false (D.s.pfst p)).elim
    beta := fun p => ((h _ _).false (D.s.pfst p)).elim
    isPair := fun p => ((h _ _).false (D.s.pfst p)).elim
    s0_eq := fun p => ((h _ _).false (D.s.pfst p)).elim
    scal_iff := fun p => ((h _ _).false (D.s.pfst p)).elim
    wRow := fun p => ((h _ _).false (D.s.pfst p)).elim
    wRow_pos := fun p => ((h _ _).false (D.s.pfst p)).elim
    chi := fun p => ((h _ _).false (D.s.pfst p)).elim
    chi_norm := fun p => ((h _ _).false (D.s.pfst p)).elim
    Hpi := fun u => EuclideanSpace ℂ (Fin (nd u))
    Hpi_dim := fun u => by rw [finrank_euclideanSpace_fin]; exact hnd u
    Jt := fun t => ((h _ _).false t).elim
    piB := fun p => ((h _ _).false (D.s.pfst p)).elim
    piB_unit := fun p => ((h _ _).false (D.s.pfst p)).elim
    pval_eq := fun p => ((h _ _).false (D.s.pfst p)).elim }⟩
end Formalism.MainNotions.S.Inh
