-- Prove2me | Theorems.hex_3f.hex_5a.Thm_GlobalTheory_ThK_PlaneEv_LineDer_derivLines
-- name    : GlobalTheory.ThK.PlaneEv.LineDer.derivLines
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:30:43.628889+00:00
-- url     : https://prove2.me/theorems/3f5a70cf-ec1a-5b17-891c-b85ab8b4d2d9
-- title:
--   Line Der: deriv Lines
-- statement:
--   The Line Der construction uses the deriv Lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDerivativeExistence.lean#L32-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDerivativeExistence.lean#L32-L61

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDerivativeExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.LineDer
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ThK.PlaneEv.LineDer.derivLines : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (α β κ : Type) [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] (ψ : AddChar (AF F) ℂ) (JA : Matrix α α (AE F E))
    (JB : Matrix β β (AE F E)) (co : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ), IsStd ψ → GlobalTheory.RealLift.DerEx →
    GlobalTheory.RealLift.ActsLaws → HasDH F κ ∧
      (∀ u : Matrix α β (AE F E), At (evI F) u → ∀ f f₁ : SInf F κ,
        ActsD (evI F) (fun t => co.rho ψ (realAd F t • u)) f f₁ ↔ ⇑f₁ = dH (cw co u).1 (cw co u).2 ⇑f) ∧
      ∀ a b : κ → mixedEmbedding.mixedSpace F, ∃ u : Matrix α β (AE F E), At (evI F) u ∧ cw co u = (a, b) := by sorry
