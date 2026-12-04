-- Prove2me | Theorems.hex_11.hex_a4.Thm_GlobalTheory_Mem_HD_RamBoth_unrAt_of_pair
-- name    : GlobalTheory.Mem.HD.RamBoth.unrAt_of_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:49:41.821329+00:00
-- url     : https://prove2.me/theorems/11a48bed-11ea-5679-bafb-489c0d0e16f0
-- title:
--   Ram Both: unr At of pair
-- statement:
--   The Ram Both construction uses the unr At of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleCharRamifiedAtAllPrimesOverPlace.lean#L76-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleCharRamifiedAtAllPrimesOverPlace.lean#L76-L124

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPair
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleCharRamifiedAtAllPrimesOverPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HD GlobalTheory.Mem.HD.RamBoth

theorem GlobalTheory.Mem.HD.RamBoth.unrAt_of_pair {E : Type} [Field E] [NumberField E] {F : Type} [Field F] [NumberField F] [Algebra F E]
    [DecidableEq (HeightOneSpectrum (𝓞 E))] (χ : HChar E) {v : HeightOneSpectrum (𝓞 F)} {w P : HeightOneSpectrum (𝓞 E)}
    (hw : w.under (𝓞 F) = v) (hP : P.under (𝓞 F) = v) (hne : w ≠ P) (hS : aboveF (L := E) F v = {w, P})
    (hp : (Ideal.absNorm w.asIdeal).Prime) (hF : χ.TrivOn F) (ht : χ.TameAt w) (hun : χ.UnrAt P) : χ.UnrAt w := by sorry
