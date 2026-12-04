-- Prove2me | solution 1 for GlobalTheory.LevelEquivCompare.cuspA_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:20:22.073082+00:00
-- url     : https://prove2.me/submissions/7232299e-27f1-4637-854e-ff69f7a87f30

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_65.hex_9b.Thm_Formalism_L2_Pj_relab_injective
import Theorems.hex_4d.hex_7d.Thm_Formalism_L2_Pj_relab_rt_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d9.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_not_inPsi_both


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelEquivCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.FieldBC GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LevelEquivCompare
theorem _root_.solution {T : Core D} (h : LawsM T) {j : ℕ} (hj : InR D j) {a a' : (D.host.E →+* ℂ) × ℕ → ℕ} (n : ℕ)
    (ha : ∀ τ i, i < (T.Q.Dw j).mult τ → a (τ, i) = a' (τ, i)) : T.cuspA j a n = T.cuspA j a' n := by
  have hex : ex (T.Q.Dw j) a n = ex (T.Q.Dw j) a' n := by
    funext x
    rcases x with _ | ⟨τ, i⟩
    · rfl
    · exact ha τ i i.2
  have hla : ∀ σ, GoodEmb T.Q.c σ → laU (T.U j σ) a n = laU (T.U j σ) a' n := by
    intro σ hσ
    obtain ⟨h1, h2, -⟩ := h.unf j hj σ hσ
    have hs : Function.Surjective (relab (E := D.host.E) T.Q.c σ) :=
      Finite.injective_iff_surjective.1 (relab_injective _ σ)
    funext k τ i
    have hp0 := (h2 k).1
    have hi := i.2
    have hτ : τ.1 (T.Q.H.rt : D.host.E) = T.Q.H.rt0 := ((h2 k).2 τ.1).1 τ.2
    unfold laU
    split_ifs with hh
    · rw [ha]
      rw [Datum.mult, if_pos ((relab_rt_iff _ σ hσ _).1 (by rw [Function.rightInverse_invFun hs]; exact hτ))]
      omega
    · rw [ha]
      rw [Datum.mult, if_neg fun h' => ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.not_inPsi_both T.Q.H τ.1 ⟨hτ, by
        have := (relab_rt_iff _ σ hσ _).2 h'
        rw [Function.rightInverse_invFun hs] at this
        exact this⟩]
      omega
  ext f
  rw [mem_cusp, mem_cusp, sec, sec, hex]
  exact and_congr_right fun _ => forall_congr' fun σ => forall_congr' fun hσ => by rw [hla σ hσ]
end GlobalTheory.LevelEquivCompare
