-- Prove2me | Theorems.hex_29.hex_6a.Thm_Formalism_RepresentationBoundsCohomology_N2_GPair_kills_pow_of_dvd
-- name    : Formalism.RepresentationBoundsCohomology.N2.GPair.kills_pow_of_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:08:29.802282+00:00
-- url     : https://prove2.me/theorems/296a51ce-d919-56a9-8be0-e38d77709edb
-- title:
--   GPair: kills pow of dvd
-- statement:
--   The GPair construction uses the kills pow of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/MemSpanOfFrobeniusMemSpan.lean#L141-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/MemSpanOfFrobeniusMemSpan.lean#L141-L147

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {G : GBase ℓ A}
  {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]

theorem Formalism.RepresentationBoundsCohomology.N2.GPair.kills_pow_of_dvd (P : GPair G D) {c : ℤ_[ℓ]} {v : ℕ} {a : A}
    (hc : c ∣ (ℓ : ℤ_[ℓ]) ^ v) (h : P.Kills (algebraMap ℤ_[ℓ] A c * a)) :
    P.Kills ((ℓ : A) ^ v * a) := by sorry
