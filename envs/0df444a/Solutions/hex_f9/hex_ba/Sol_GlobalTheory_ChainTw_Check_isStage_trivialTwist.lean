-- Prove2me | solution 1 for GlobalTheory.ChainTw.Check.isStage_trivialTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:30:27.715791+00:00
-- url     : https://prove2.me/submissions/bbbd2d45-8546-4b91-989f-8814b598bbaf

import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_bf.hex_98.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsStageTrivialTwist
import Theorems.hex_68.hex_a7.Thm_GlobalTheory_ChainTw_Check_eq_triv
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_95.hex_c4.Thm_GlobalTheory_Member_LatSelfDual_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
open GlobalTheory GlobalTheory.ChainTw GlobalTheory.ChainTw.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ChainTw.Check
theorem _root_.solution {c : Com D} (h : c.P.H = ⊥) {j : ℕ} {s : PiLocalization₂ D} (hs : s.Is c j) : ∃ ξ, IsStage c (tw0 c ξ) j s := by
  obtain ⟨hr, ξ, e⟩ := hs.lev
  refine ⟨ξ, hr, ?_, ⟨hs.rank, hs.sigOK, hs.sig, hs.par, hs.selfDual, hs.frame, hs.base, ⟨hr, _, rfl⟩, hs.haar, hs.fund⟩⟩
  rw [e, eq_triv c.P h]; rfl
end GlobalTheory.ChainTw.Check
