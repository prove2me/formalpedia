-- Prove2me | Theorems.hex_3f.hex_af.Thm_GlobalTheory_AwayFix_awayIdem_fst
-- name    : GlobalTheory.AwayFix.awayIdem_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:46.017118+00:00
-- url     : https://prove2.me/theorems/3fafbf01-a5b5-5fb5-8fb1-30c618984f44
-- title:
--   Away Fix: away Idem fst
-- statement:
--   The Away Fix construction uses the away Idem fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvFinAwayIdemOfNotMem.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvFinAwayIdemOfNotMem.lean#L35-L35

import Mathlib
import Definitions.hex_c9.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMemSecFinHyperbolic
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinAwayIdemOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.SWLit
open GlobalTheory GlobalTheory.AwayFix
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.AwayFix.awayIdem_fst (S : Finset (HeightOneSpectrum (𝓞 F))) : (awayIdem S).1 = 0 := by sorry
