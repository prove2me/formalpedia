-- Prove2me | Theorems.hex_18.hex_0e.Thm_GlobalTheory_IsoCompl_proj_sum
-- name    : GlobalTheory.IsoCompl.proj_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:47:26.038458+00:00
-- url     : https://prove2.me/theorems/180e82f6-c43a-54ab-a89e-7ef23b047658
-- title:
--   Iso Compl: proj sum
-- statement:
--   The Iso Compl construction uses the proj sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L83-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L83-L98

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

theorem GlobalTheory.IsoCompl.proj_sum {E R : Type} [Field E] [CommRing R] {w v : ℕ} (ι : E →+* R) (f : Matrix (Fin w) (Fin w) E)
    (g : Matrix (Fin v) (Fin v) E) (x : Matrix (Fin w) (Fin v) R) (hfx : f.map ι * x * g.map ι = 0) (p : Fin w) (q : Fin v) :
    ∑ pq' : Fin w × Fin v, ι ((Matrix.single pq'.1 pq'.2 (1 : E) - f * Matrix.single pq'.1 pq'.2 (1 : E) * g) p q) *
      x pq'.1 pq'.2 = x p q := by sorry
