-- Prove2me | Theorems.hex_44.hex_33.Thm_GlobalTheory_TorRef_isCone_posPart_iff
-- name    : GlobalTheory.TorRef.isCone_posPart_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:49:35.742145+00:00
-- url     : https://prove2.me/theorems/443305b3-bdfa-5ad2-86cf-254301834c5c
-- title:
--   Tor Ref: is Cone pos Part iff
-- statement:
--   The Tor Ref construction uses the is Cone pos Part iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RefinementHolds.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RefinementHolds.lean#L61-L71

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RefinementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ShFam
open GlobalTheory GlobalTheory.TorRef
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]

theorem GlobalTheory.TorRef.isCone_posPart_iff (hF : IsPolFanOn bar φ X) {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X} :
    IsCone bar (posPart φ) γ ↔ IsCone bar φ γ := by sorry
