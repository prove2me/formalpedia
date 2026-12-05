-- Prove2me | Theorems.hex_06.hex_c3.Thm_GlobalTheory_IsoCompl_annih_step
-- name    : GlobalTheory.IsoCompl.annih_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:48:15.511566+00:00
-- url     : https://prove2.me/theorems/06c3e431-60a8-537d-b85d-68856bcb2b89
-- title:
--   Iso Compl: annih step
-- statement:
--   The Iso Compl construction uses the annih step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L416-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L416-L432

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

theorem GlobalTheory.IsoCompl.annih_step {D : D7} (V W : HSp D) {a b k : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E)
    (Q : Matrix (Fin b) (Fin V.rank) D.host.E) (P' : Matrix (Fin a) (Fin W.rank) D.host.E)
    (Q' : Matrix (Fin V.rank) (Fin b) D.host.E) (B : Fin k → Matrix (Fin W.rank) (Fin V.rank) D.host.E) (x : WO V W)
    (hxo : (Pᴴ * W.gram).map (incA D) * x * (V.gram⁻¹ * Qᴴ).map (incA D) = 0)
    (γ₀ : Matrix (Fin W.rank) (Fin V.rank) D.host.E) (c : Fin k → D.host.E) (y₁ : Matrix (Fin a) (Fin b) D.host.E)
    (hcy : γ₀ - W.gram⁻¹ * P'ᴴ * (Pᴴ * W.gram) * γ₀ * (V.gram⁻¹ * Qᴴ * (Q'ᴴ * V.gram)) = ∑ i, c i • B i + P * y₁ * Q) :
    symplO V W (x - GlobalTheory.IsoMean.emb V W P Q (P'.map (incA D) ⬝ x ⬝ Q'.map (incA D) : Mx D a b)) (γ₀.map (incA D)) =
      symplO V W x (GlobalTheory.IsoMean.cplx V W B ((Matrix.of fun (_ : Fin 1) i => c i).map (incA D))) := by sorry
