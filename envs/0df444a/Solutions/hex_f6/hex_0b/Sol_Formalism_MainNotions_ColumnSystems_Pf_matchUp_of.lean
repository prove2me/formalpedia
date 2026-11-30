-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.matchUp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:12.058098+00:00
-- url     : https://prove2.me/submissions/4b5f04df-acfd-4190-8755-4bd5fb70688c

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Theorems.hex_f9.hex_f9.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_of_facts
import Theorems.hex_00.hex_16.Thm_Formalism_MainNotions_ColumnSystems_Pf_muOf_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hF : LevFactsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc)
    (hI : SrcInjAt) : MatchUpAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ hD hH hc j m hm rz ry hd
  refine ⟨fun z => (muOf (fstOf (fun i => coarseA X.p (X.seg C0 CE1 CE2 j) (digitBlock rz ry) i)
      (fun l => cap X.p (X.seg C0 CE1 CE2 j) z.1 l) ((BD C0 CE1 CE2 X j m z.1).lettersAt z.2.1.1 z.2.1.2)) z.2.2,
      z.2.2 (Fin.last _), z.2.1.2), ?_, ?_⟩
  · intro z hz z' hz' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun t => t.2.1) h
    have h3 := congrArg (fun t => t.2.2) h
    exact hI C0 CE1 CE2 X j m rz ry z z' hz hz' (muOf_inj h1 h2) h3
  · intro z hz
    have h := chain_of_facts (hF X hD hH hc j m hm rz ry hd z hz) hz.2.2.1
    exact ⟨h.1, h.2, rfl, rfl⟩
end Formalism.MainNotions.ColumnSystems.Pf
