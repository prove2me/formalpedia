-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EGlue.ConvStripProof.twists_length_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:21:19.291668+00:00
-- url     : https://prove2.me/submissions/5a5f27d4-fa3b-4b31-a1e2-5bfeafce55a5

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_ef.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceStrip
import Theorems.hex_b8.hex_54.Thm_GlobalTheory_CompanionTheory_EGlue_ConvStripProof_twists_length_strip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.ConvStripProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.EGlue.ConvStripProof
theorem _root_.solution {N : ℕ} {u v : Tr E N} (h : u.strip = v.strip) :
    u.twists.length = v.twists.length := by
  rw [← twists_length_strip u, h, twists_length_strip]
end GlobalTheory.CompanionTheory.EGlue.ConvStripProof
