-- Prove2me | Theorems.hex_30.hex_e8.Thm_UpperTheory_V_Fr_NRep_map_map
-- name    : UpperTheory.V.Fr.NRep.map_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:08.188389+00:00
-- url     : https://prove2.me/theorems/30e826f8-8e17-5346-8c62-d18590ed31a2
-- title:
--   NRep: map map
-- statement:
--   The NRep construction uses the map map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/LeAdicClosure.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/LeAdicClosure.lean#L57-L58

import Definitions.hex_85.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ContinuousCoboundaries2
import Definitions.hex_d9.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LeAdicClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] (F : Frame l k) (n : ℕ)
open UpperTheory.V.Fr.NRep
variable {F n} {K K' : Type} [CommRing K] [CommRing K']

theorem UpperTheory.V.Fr.NRep.map_map {K'' : Type} [CommRing K''] (f : K →+* K') (f' : K' →+* K'') (ρ : NRep F n K) :
    (ρ.map f).map f' = ρ.map (f'.comp f) := by sorry
