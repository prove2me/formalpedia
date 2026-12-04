-- Prove2me | Theorems.hex_47.hex_dd.Thm_Formalism_IndefR_Fock_IoExist_piAct_diag_delta
-- name    : Formalism.IndefR.Fock.IoExist.piAct_diag_delta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:17.272422+00:00
-- url     : https://prove2.me/theorems/47dd338e-85cf-5137-b0af-dc51253e5a5d
-- title:
--   Io Exist: pi Act diag delta
-- statement:
--   The Io Exist construction uses the pi Act diag delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L708-L734
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L708-L734

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.IoExist.piAct_diag_delta (p : D.what₂.Tau → ℕ) (hpm : ∀ τ, p τ ≤ m) (a : ℤ) (e : D.what₂.Tau → ℤ)
    (t₁ : ∀ τ, Fin (p τ) → ℂ) (t₂ : ∀ τ, Fin (m - p τ) → ℂ) (t : D.what₂.Tau → Fin n → ℂ)
    (h1 : ∀ τ i, ‖t₁ τ i‖ = 1) (h2 : ∀ τ j, ‖t₂ τ j‖ = 1) (h3 : ∀ τ c, ‖t τ c‖ = 1) (ap am : D.what₂.Tau → ℕ → ℕ)
    (hap : ∀ τ, Antitone (ap τ)) (ham : ∀ τ, Antitone (am τ)) (hap0 : ∀ τ i, p τ ≤ i → ap τ i = 0)
    (ham0 : ∀ τ b, m - p τ ≤ b → am τ b = 0)
    (hcard : ∀ τ, ((Finset.range (p τ)).filter (fun i => ap τ i ≠ 0)).card +
      ((Finset.range (m - p τ)).filter (fun b => am τ b ≠ 0)).card ≤ n) :
    piAct p a e (fun τ => Matrix.diagonal (t₁ τ)) (fun τ => Matrix.diagonal (t₂ τ)) (fun τ => Matrix.diagonal (t τ))
        (delta p (fun τ => m - p τ) ap am : MvPolynomial (FVar D m n) ℂ) =
      (∏ τ, (∏ i, t₁ τ i ^ ((ap τ i : ℤ) + a - e τ)) * (∏ j, t₂ τ j ^ (-(am τ j : ℤ) - a - e τ)) *
        ∏ c, t τ c ^ nuDelta n m p e ap am τ c) • delta p (fun τ => m - p τ) ap am := by sorry
