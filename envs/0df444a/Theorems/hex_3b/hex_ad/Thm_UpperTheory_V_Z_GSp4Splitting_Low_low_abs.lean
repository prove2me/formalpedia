-- Prove2me | Theorems.hex_3b.hex_ad.Thm_UpperTheory_V_Z_GSp4Splitting_Low_low_abs
-- name    : UpperTheory.V.Z.GSp4Splitting.Low.low_abs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:29:27.01445+00:00
-- url     : https://prove2.me/theorems/3bad6490-bc6e-5b44-ba3d-258274f45acb
-- title:
--   Low: low abs
-- statement:
--   The Low construction uses the low abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeB.lean#L134-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeB.lean#L134-L228

import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Definitions.hex_dd.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGK
import Definitions.hex_7c.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGl
import Definitions.hex_74.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PLieInv
import Definitions.hex_83.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz Formalism.REAL
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem UpperTheory.V.Z.GSp4Splitting.Low.low_abs {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Group Γ] [TopologicalSpace Γ] (bar : ι → ι)
    (κ : ι → Γ → Matrix (Fin n) (Fin n) ℂ) (E : ι → Fin n → Fin n → Module.End ℂ M) (ρ : Γ → Module.End ℂ M)
    (hK : IsKD bar κ) (hG : IsGK bar κ E ρ) (l : ι → Fin n → ℤ) (s : ℤ) (hd : KTypeData bar κ ρ l s) (τ : ι)
    (lam : Fin n → ℤ) (hlam : Antitone lam) (h1 : ∀ a, l τ a = lam a - (a : ℕ))
    (h2 : ∀ a, l (bar τ) a = -lam a - ((n : ℤ) - 1) + (a : ℕ)) :
    ∃ (ν : Fin n → ℝ) (ψ : M), ψ ≠ 0 ∧ KHighest (fun _ => true) (fun a b => E τ a b - E (bar τ) b a) ν ψ ∧
      Cone (m0 lam - ν) := by sorry
