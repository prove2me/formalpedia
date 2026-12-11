-- Prove2me | Theorems.hex_3d.hex_b9.Thm_GlobalTheory_CompanLocP_locP_companion_le
-- name    : GlobalTheory.CompanLocP.locP_companion_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:41:32.219138+00:00
-- url     : https://prove2.me/theorems/3db9e169-f5b0-5aea-9c60-2092d3bdd666
-- title:
--   Compan Loc P: loc P companion le
-- statement:
--   The Compan Loc P construction uses the loc P companion le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeLocalizationCompanionLatticeEqOfLocalizatio.lean#L103-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeLocalizationCompanionLatticeEqOfLocalizatio.lean#L103-L118

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeLocalizationCompanionLatticeEqOfLocalizatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open Formalism.UG (bc prV)
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanLocP

theorem GlobalTheory.CompanLocP.locP_companion_le {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (sp : Spaces R F E) {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (a : 𝓞 E) (q : Ideal (𝓞 E)) [q.IsPrime]
    (Λ Λ' : Submodule (𝓞 E) (Fin N → E)) (hΛ' : Λ'.FG)
    (h : Formalism.HermitianLatticesTheory.localization₂ q Λ = Formalism.HermitianLatticesTheory.localization₂ q Λ')
    (h' : Formalism.HermitianLatticesTheory.localization₂ (q.comap (RingOfIntegers.mapRingHom (sp.cm.sig : E →+* E))) Λ =
      Formalism.HermitianLatticesTheory.localization₂ (q.comap (RingOfIntegers.mapRingHom (sp.cm.sig : E →+* E))) Λ') :
    Formalism.HermitianLatticesTheory.localization₂ q (compan (sp := sp) J a Λ) ≤ Formalism.HermitianLatticesTheory.localization₂ q (compan (sp := sp) J a Λ') := by sorry
