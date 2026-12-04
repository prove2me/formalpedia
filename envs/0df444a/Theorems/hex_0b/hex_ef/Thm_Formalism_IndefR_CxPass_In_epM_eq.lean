-- Prove2me | Theorems.hex_0b.hex_ef.Thm_Formalism_IndefR_CxPass_In_epM_eq
-- name    : Formalism.IndefR.CxPass.In.epM_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:33:54.532243+00:00
-- url     : https://prove2.me/theorems/0bef7f96-ade4-5fa0-9106-77186f1fe4ab
-- title:
--   In: ep M eq
-- statement:
--   The In construction uses the ep M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassA.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassA.lean#L56-L67

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_bb.hex_8e.Def_Formalism_LocalToGlobal_IndefiniteReal_TraceOfDiag
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_94.hex_1f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassA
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
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)

theorem Formalism.IndefR.CxPass.In.epM_eq (h1 : I.ρf 1 = 1) (hm : ∀ g h, I.ρf (g * h) = I.ρf g * I.ρf h) (P : Subgroup G) (ψ : P →* Kˣ)
    (χ : P →* (𝓞 K)ˣ) (hχ : ∀ h, (((χ h : (𝓞 K)ˣ) : 𝓞 K) : K) = ((ψ h : Kˣ) : K)) :
    (I.epM P ψ).mulVecLin = Formalism.IndefR.TransferLatticeStatement.epP P χ (I.rep h1 hm) := by sorry
