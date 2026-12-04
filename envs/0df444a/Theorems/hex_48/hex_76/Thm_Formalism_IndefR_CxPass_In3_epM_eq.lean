-- Prove2me | Theorems.hex_48.hex_76.Thm_Formalism_IndefR_CxPass_In3_epM_eq
-- name    : Formalism.IndefR.CxPass.In3.epM_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:49:36.477605+00:00
-- url     : https://prove2.me/theorems/487654a6-28c4-53ba-9d26-5871e219d9db
-- title:
--   In3: ep M eq
-- statement:
--   The In3 construction uses the ep M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CutPassage3SOfSteps.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CutPassage3SOfSteps.lean#L30-L40

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_94.hex_1f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassA
import Definitions.hex_89.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage3SOfSteps
import Theorems.hex_0b.hex_ef.Thm_Formalism_IndefR_CxPass_In_epM_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)

theorem Formalism.IndefR.CxPass.In3.epM_eq (h1 : I.ρf 1 = 1) (hm : ∀ g h, I.ρf (g * h) = I.ρf g * I.ρf h) (P : Subgroup G) (ψ : P →* Kˣ)
    (χ : P →* (𝓞 K)ˣ) (hχ : ∀ h, (((χ h : (𝓞 K)ˣ) : 𝓞 K) : K) = ((ψ h : Kˣ) : K)) :
    (I.epM P ψ).mulVecLin = Formalism.IndefR.TransferLatticeStatement.epP P χ (I.rep h1 hm) := by sorry
