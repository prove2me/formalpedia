-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.intM_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:19.119526+00:00
-- url     : https://prove2.me/submissions/cfac1e73-ca13-440f-bbba-c17fc3153404

import Definitions.hex_c7.hex_1b.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocBox
import Definitions.hex_bb.hex_35.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocCount
import Definitions.hex_03.hex_df.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterUnit
import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
theorem _root_.solution {r d c : ℕ} (x : Matrix (Fin (r + d)) (Fin (r + c)) (Cv v)) :
    IntM x ↔ IntM (bAA x) ∧ IntM (bDA x) ∧ IntM (bAD x) ∧ IntM (bDD x) := by
  refine ⟨fun h => ⟨fun _ _ => h _ _, fun _ _ => h _ _, fun _ _ => h _ _, fun _ _ => h _ _⟩,
    fun ⟨h1, h2, h3, h4⟩ i j => ?_⟩
  induction i using Fin.addCases <;> induction j using Fin.addCases
  exacts [h1 _ _, h3 _ _, h2 _ _, h4 _ _]
end CompanionTheory.D.Upq.DoubleCosetLemmas
