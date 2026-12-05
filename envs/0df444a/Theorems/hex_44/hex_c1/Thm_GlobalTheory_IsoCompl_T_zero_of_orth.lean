-- Prove2me | Theorems.hex_44.hex_c1.Thm_GlobalTheory_IsoCompl_T_zero_of_orth
-- name    : GlobalTheory.IsoCompl.T_zero_of_orth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:46:54.59871+00:00
-- url     : https://prove2.me/theorems/44c18aa9-66fa-51cd-9f2b-25abc019e8c7
-- title:
--   Iso Compl: T zero of orth
-- statement:
--   The Iso Compl construction uses the T zero of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L338-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L338-L351

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.MixModel
variable {D : D7} (V W : HSp D) {a b : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E)
  (Q : Matrix (Fin b) (Fin V.rank) D.host.E)

theorem GlobalTheory.IsoCompl.T_zero_of_orth (x : WO V W) (h : ∀ y : Mx D a b, symplO V W x (GlobalTheory.IsoMean.emb V W P Q y) = 0) :
    (Pᴴ * W.gram).map (incA D) * x * (V.gram⁻¹ * Qᴴ).map (incA D) = 0 := by sorry
