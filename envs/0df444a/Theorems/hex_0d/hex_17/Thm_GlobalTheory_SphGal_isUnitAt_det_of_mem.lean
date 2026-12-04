-- Prove2me | Theorems.hex_0d.hex_17.Thm_GlobalTheory_SphGal_isUnitAt_det_of_mem
-- name    : GlobalTheory.SphGal.isUnitAt_det_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:19:52.399129+00:00
-- url     : https://prove2.me/theorems/0d17d111-5589-58af-b066-204906da4461
-- title:
--   Sph Gal: is Unit At det of mem
-- statement:
--   The Sph Gal construction uses the is Unit At det of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SatakeParametersOfTwist.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SatakeParametersOfTwist.lean#L19-L33

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.SphGal
open GlobalTheory.LFun GlobalTheory.PRep
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {m : ℕ}

theorem GlobalTheory.SphGal.isUnitAt_det_of_mem {k : GL (Fin m) (w.adicCompletion E)} (hk : k ∈ KGL w m) :
    Formalism.L2.Host.IsUnitAt w (Matrix.GeneralLinearGroup.det k) := by sorry
