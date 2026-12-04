-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.bigS_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:59:52.748813+00:00
-- url     : https://prove2.me/submissions/4d6b3c58-951a-4b07-b434-f48db71bbed3

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_bc.hex_80.Thm_Formalism_L2_SG_LoopTieOf_pfst_recP
import Theorems.hex_64.hex_7d.Thm_Formalism_L2_SG_LoopTieOf_psnd_recP
import Theorems.hex_1c.hex_86.Thm_Formalism_L2_SG_LoopTieOf_gterm_ne
import Theorems.hex_8e.hex_d3.Thm_Formalism_L2_SG_LoopTieOf_corank_of_pair
import Theorems.hex_bd.hex_7f.Thm_Formalism_L2_SG_LoopTieOf_G_ne_of_Gt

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution (T : TermTie D) {u u' : D.what₂.Word} (s : ℕ) :
    ∀ x ∈ LoopsCut.bigS (Y.tO u u') s, ∃ h : rowL x.1 = rowL x.2,
      (fun p => Formalism.MainNotions.BridgeLemma.clsND T s p ∨ Formalism.MainNotions.BridgeLemma.clsDeg T s p) (recP (hI := hI) x h) := by
  intro x hx
  obtain ⟨⟨h1, h2, h⟩, hs⟩ := hx
  refine ⟨h, ?_⟩
  have g1 := gterm_ne (hI := hI) _ x.1 (pfst_recP x h) (G_ne_of_Gt x.1 h1)
  have g2 := gterm_ne (hI := hI) _ x.2 (psnd_recP x h) (G_ne_of_Gt x.2 h2)
  have e0 : D.s.s0 (recP (hI := hI) x h) = s := (corank_of_pair x h).trans hs
  by_cases hn : Formalism.MainNotions.BridgeLemma.ndP T (recP (hI := hI) x h)
  · exact Or.inl ⟨g1, g2, e0, hn⟩
  · exact Or.inr ⟨g1, g2, e0, hn⟩
end Formalism.L2.SG.LoopTieOf
