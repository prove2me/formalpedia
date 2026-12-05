-- Prove2me | Theorems.hex_06.hex_71.Thm_GlobalTheory_IsoCompl_sandwich_single_apply
-- name    : GlobalTheory.IsoCompl.sandwich_single_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:47:47.139471+00:00
-- url     : https://prove2.me/theorems/0671ed63-fa14-514d-9d38-400673389285
-- title:
--   Iso Compl: sandwich single apply
-- statement:
--   The Iso Compl construction uses the sandwich single apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L73-L75

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
variable {E R : Type} [Field E] [CommRing R] {k w v a b : ℕ}

theorem GlobalTheory.IsoCompl.sandwich_single_apply (f : Matrix (Fin w) (Fin w) E) (g : Matrix (Fin v) (Fin v) E) (p p' : Fin w)
    (q q' : Fin v) : (f * Matrix.single p' q' (1 : E) * g) p q = f p p' * g q' q := by sorry
