-- Prove2me | Theorems.hex_26.hex_36.Thm_GlobalTheory_VolIdent_vol_integrableOn_iff
-- name    : GlobalTheory.VolIdent.vol_integrableOn_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:35:54.998353+00:00
-- url     : https://prove2.me/theorems/2636e5bf-1187-509e-bcaf-2720eea06dbf
-- title:
--   Vol Ident: vol integrable On iff
-- statement:
--   The Vol Ident construction uses the vol integrable On iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VolIntegrableOnIff.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VolIntegrableOnIff.lean#L30-L40

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_19.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBplusNeZero
import Definitions.hex_b1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolIntegrableOnIff
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory GlobalTheory.VolIdent
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.VolIdent.vol_integrableOn_iff {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {t : T} (M M' : Vol G)
    (hM : M.Is t) (hM' : M'.Is t) {X : Node} (hX : X.InRange D.R.m) (f : GA D (G.V X) → ℂ)
    (hf : ∀ γ ∈ GQ (G.V X), ∀ u, f (γ * u) = f u) :
    IntegrableOn f (M.fd X) (M.ν X) ↔ IntegrableOn f (M'.fd X) (M'.ν X) := by sorry
